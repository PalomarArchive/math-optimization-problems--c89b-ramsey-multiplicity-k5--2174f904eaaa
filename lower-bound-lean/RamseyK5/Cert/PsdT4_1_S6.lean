module

public import RamseyK5.Cert.PsdT4_1
public import RamseyK5.Cert.PsdT4_1_S4

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_1_psd_s6 : checkKroneckerPsdSlice 64 272 24057199 64 288230376151711744 8 272 204 34 b4_1_fwd b4_1_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
