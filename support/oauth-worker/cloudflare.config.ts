import { bindings, defineConfig } from "cf/config";

export default defineConfig((ctx) => {
	switch (ctx.mode) {
		case "dev": {
			return {
				worker: {
					name: "abella-web-oauth-dev",
					compatibilityDate: "2026-10-23",
					entrypoint: "src/index.ts",
					observability: {
						enabled: true,
					},
					env: {
						GITHUB_CLIENT_ID: bindings.text("Ov23liHFsnnDvfvvg7fZ"),
						GITHUB_CLIENT_SECRET: bindings.secret(),
						ALLOWED_ORIGIN: bindings.text("http://127.0.0.1:8000"),
						REDIRECT_URI: bindings.text("http://127.0.0.1:8000/web/github-callback.html"),
					},
				},
			};
		}
		case "production": {
			return {
				worker: {
					name: "abella-web-oauth",
					compatibilityDate: "2026-10-23",
					entrypoint: "src/index.ts",
					workersDev: false,
					observability: {
						enabled: true,
					},
					domains: [
						"oauth.abella-prover.org",
					],
					env: {
						GITHUB_CLIENT_ID: bindings.text("Ov23lij3esU9SVP6NPzv"),
						GITHUB_CLIENT_SECRET: bindings.secret(),
						ALLOWED_ORIGIN: bindings.text("https://web.abella-prover.org"),
						REDIRECT_URI: bindings.text("https://web.abella-prover.org/github-callback.html"),
					},
				},
			};
		}
		default: {
			return {
				worker: {
					name: "abella-web-oauth",
					compatibilityDate: "2026-10-23",
					entrypoint: "src/index.ts",
					observability: {
						enabled: true,
					},
				},
			};
		}
	}
});
