import { bindings, defineConfig } from "cf/config";

export default defineConfig((ctx) => {
	switch (ctx.mode) {
		case "production": {
			return {
				worker: {
					name: "abella-web-zips",
					compatibilityDate: "2026-10-23",
					entrypoint: "src/index.ts",
					workersDev: false,
					observability: {
						enabled: true,
					},
					domains: [
						"zips.abella-prover.org",
					],
					env: {
						ZIPS: bindings.kv({
							id: "555b5b1135594128bfa286ce39c95a22",
						}),
					},
				},
			};
		}
		default: {
			return {
				worker: {
					name: "abella-web-zips-dev",
					compatibilityDate: "2026-10-23",
					entrypoint: "src/index.ts",
					observability: {
						enabled: true,
					},
					env: {
						ZIPS: bindings.kv({
							id: "35d147ac0e0c4b6685c0ebe02001c153",
						}),
					},
				},
			};
		}
	}
});
