# Abella Web deployment

Deploys the built `web/` tree as Cloudflare Workers Static Assets on
`web.abella-prover.org`. This is an assets-only Worker, independent of
the OAuth (`support/oauth-worker`) and ZIP (`support/share-worker`)
Workers.

Normally deployed through the repository root:

```sh
make publish-web
```

That rebuilds `web/`, verifies the stamped asset references, removes
`web/.test/` and `*.map` files, and runs `cf deploy ../../web` from
this directory, using `cloudflare.config.ts`. `make publish-web-dry-run`
validates without uploading.

Response headers come from `support/web/_headers`, copied to
`web/_headers` by `make web`. The `domains` entry in
`cloudflare.config.ts` attaches `web.abella-prover.org` as a Worker
Custom Domain; confirm that the route and DNS record appear after
deployment.

First-time Cloudflare setup uses `npx cf auth login` (separate from any
old Wrangler login). `cf` loads `cloudflare.config.ts` using Node's
native TypeScript type stripping, so publishing needs a recent Node
(`^22.23.0`, `^24.22.0`, or `^26.12.0`) from a build with stripping
enabled, such as the official nodejs.org builds.
