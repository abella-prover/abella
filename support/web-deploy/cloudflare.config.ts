import { defineConfig } from "cf/config";

export default defineConfig({
	worker: {
		name: "abella-web",
		compatibilityDate: "2026-11-08",
		workersDev: true,
		assets: {
			notFoundHandling: "404-page",
		},
		domains: [
			"web.abella-prover.org",
		],
	},
});
