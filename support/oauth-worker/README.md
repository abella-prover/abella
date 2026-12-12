# Abella Web OAuth Worker

Token-exchange Worker for the GitHub OAuth flow in Abella Web. It is a
separate npm package; `make web` does not install or build it.

The Worker is deliberately small: two routes, no storage, no sessions,
and no token persistence. It is the only component that knows the OAuth
client secret.

## Routes

Every route requires an exact `Origin` match against `ALLOWED_ORIGIN`.
Responses carry `Cache-Control: no-store` and
`X-Content-Type-Options: nosniff`. CORS is never a wildcard and never
allows credentials.

### `GET /github/config`

Returns the public configuration needed to start a flow:

```http
GET /github/config
Origin: https://web.abella-prover.org
```

```json
{
  "clientId": "Iv1.0123456789abcdef",
  "redirectUri": "https://web.abella-prover.org/github-callback.html"
}
```

The response never contains the client secret. If any required variable
is missing, the route returns `503` and the frontend keeps the OAuth
button hidden.

### `POST /github/token`

Exchanges an authorization code with PKCE:

```http
POST /github/token
Origin: https://web.abella-prover.org
Content-Type: application/json

{"code":"...","codeVerifier":"..."}
```

Success returns only `token` and `scope`:

```json
{"token":"gho_...","scope":"public_repo"}
```

Errors use the same shape:

```json
{"error":"invalid_code","message":"GitHub rejected the code."}
```

Status mapping:

- `400`: invalid request, malformed JSON, missing fields, or a code that
  GitHub rejects;
- `403`: missing or mismatched origin;
- `405`: method not allowed;
- `413`: body larger than 4 KiB;
- `502`: GitHub failure, redirect, or network failure;
- `503`: Worker misconfigured;
- `504`: upstream timeout.

The Worker derives `redirect_uri` from `REDIRECT_URI`; it ignores any
client-supplied redirect URI. It sends `client_id`, `client_secret`,
`code`, `redirect_uri`, and `code_verifier` to GitHub's token endpoint,
uses a 10-second timeout, and does not follow redirects. GitHub's HTTP
200 error responses map to safe messages; `refresh_token`, `token_type`,
and any other fields are dropped.

## Local development

Use the loopback origin `http://127.0.0.1:8000`, not `localhost`. The
development OAuth App, the Worker environment, and the frontend build
must all agree on that exact origin.

### Development OAuth App

Register a separate GitHub OAuth App for local work. Do not use the
production app or the production client secret on a development machine.

- Application name: `Abella Web (dev)`
- Homepage URL: `http://127.0.0.1:8000/web/`
- Authorization callback URL:
  `http://127.0.0.1:8000/web/github-callback.html`
- Leave "Expire access tokens" disabled.

The callback URL must match exactly and must not rely on wildcard
matching.

### Local secret

Install dependencies, then copy the example secret file:

```sh
npm install
cp .dev.vars.example .dev.vars
```

Put the development client secret in `.dev.vars`:

```text
GITHUB_CLIENT_SECRET=...
```

`.dev.vars` is gitignored. `cf dev` loads it with
`cf dev --mode dev` (that is, `npm run dev`). Never commit it and never
put the secret in `cloudflare.config.ts`, the frontend, or this README.

The public development settings live in the `dev` case of
`cloudflare.config.ts`, as `bindings.text(...)` values:

```text
GITHUB_CLIENT_ID=<development client id>
ALLOWED_ORIGIN=http://127.0.0.1:8000
REDIRECT_URI=http://127.0.0.1:8000/web/github-callback.html
```

### Run it

```sh
npm run dev
```

The Worker listens on `http://127.0.0.1:8787`. Serve the repository root
so `/web` and `/examples` share an origin:

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

Build the frontend against the local Worker:

```sh
cd support
npm run web:build:dev
```

Then open `http://127.0.0.1:8000/web/`. The callback page is
`http://127.0.0.1:8000/web/github-callback.html`.

Check the routes without a browser:

```sh
curl -i -H 'Origin: http://127.0.0.1:8000' \
  http://127.0.0.1:8787/github/config
```

A probe exchange with a fake code should return `400 invalid_code`, not
a network error, if GitHub is reachable and the client credentials are
correct:

```sh
curl -i -X POST \
  -H 'Origin: http://127.0.0.1:8000' \
  -H 'Content-Type: application/json' \
  -d '{"code":"probe","codeVerifier":"probe"}' \
  http://127.0.0.1:8787/github/token
```

If you serve `web/` as the document root instead, the app moves to `/`
and the callback path becomes `/github-callback.html`; update the OAuth
App, the Worker `REDIRECT_URI`, and the frontend build to match.

## Configuration

`cloudflare.config.ts` defines `dev` and `production` cases, selected
with `cf`'s `--mode` flag (`cf dev --mode dev`,
`cf deploy --mode production`).

| Variable | Kind | Notes |
| --- | --- | --- |
| `GITHUB_CLIENT_ID` | plain var | Public OAuth App client ID |
| `GITHUB_CLIENT_SECRET` | secret | Declared with `bindings.secret()`; set with `cf workers secrets update` |
| `ALLOWED_ORIGIN` | plain var | Exact site origin |
| `REDIRECT_URI` | plain var | Exact registered callback URL |

The production case records the public OAuth App client ID. The client
secret is supplied with
`cf workers secrets update GITHUB_CLIENT_SECRET --worker abella-web-oauth`.
Until every required variable is present, `GET /github/config` returns
`503` and the frontend falls back to personal access tokens.

`cf` loads `cloudflare.config.ts` using Node's native TypeScript type
stripping, so it needs a recent Node (`^22.23.0`, `^24.22.0`, or
`^26.12.0`) from a build with stripping enabled, such as the official
nodejs.org builds.

## Deployment

1. Create the production OAuth App with homepage
   `https://web.abella-prover.org/` and callback
   `https://web.abella-prover.org/github-callback.html`.
2. Record its client ID in the `production` case's `env` in
   `cloudflare.config.ts`.
3. Set the client secret:
   ```sh
   npx cf workers secrets update GITHUB_CLIENT_SECRET --worker abella-web-oauth
   ```
4. Run the checks and deploy:
   ```sh
   npm run check
   npm test
   npm run deploy
   ```
5. The production case's `domains` entry attaches
   `oauth.abella-prover.org` as a Worker Custom Domain. Confirm that the
   route and DNS record appear after deployment.
6. Add that exact origin to the site's `connect-src` CSP and build the
   frontend against it. `web/README.md` covers the CSP, COOP, and
   callback-page headers.

`make publish-web` never deploys this Worker. Deployment is an
independent operation with its own environment and secret.

## Rate limiting

Configure a Cloudflare rate-limit rule in the dashboard. On the free
plan, create one rule:

- expression: Path equals `/github/token`;
- limit: 5 requests per 10 seconds per IP;
- action: block for 10 seconds.

This is approximately 30 requests per minute. The free plan supports
only Path matching and a 10-second window. Paid plans can use 30
requests per minute with a 60-second block.

The Worker does not keep a distributed counter. PKCE makes stolen codes
hard to use; the rate limit is for abuse and cost control.

## Secret rotation

1. Generate a new client secret in the GitHub OAuth App.
2. Run `npx cf workers secrets update GITHUB_CLIENT_SECRET --worker abella-web-oauth`.
3. Verify a new sign-in works.
4. Invalidate the old secret in GitHub if the UI offers that step.
5. If the secret was exposed, review Worker analytics for unusual
   traffic and ask affected users to revoke the app in GitHub settings.

The Worker does not log request bodies, codes, verifiers, tokens, or
`Authorization` headers.

## Security properties

- The client secret exists only as a Cloudflare secret.
- PKCE S256 is required end to end; the verifier stays in the main tab.
- The redirect URI is fixed by the Worker configuration.
- CORS allows only the exact site origin, with `Vary: Origin`.
- Request bodies are capped at 4 KiB; codes and verifiers have length
  limits.
- Upstream exchanges use a 10-second timeout and manual redirects.
- GitHub error responses are mapped to fixed, safe messages.
- The Worker stores nothing and returns only `token` and `scope`.

## Rollback

Remove `GITHUB_CLIENT_ID` from the deployed configuration, or disable the
route, and `GET /github/config` returns `503`. The frontend then hides
the OAuth button and leaves the PAT path available without a static-site
redeploy.

## Testing

From this directory:

```sh
npm run check
npm test
```

From the repository root:

```sh
make oauth-worker-check
```

The tests mock `fetch`; they never contact GitHub and never use real
OAuth secrets.
