module

public import RamseyK5.Cert.PsdT4_0
public import RamseyK5.Cert.SymQ4_3

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_0_psd_s0 : checkKroneckerPsdSlice 64 272 21455972 64 288230376151711744 8 272 0 34 b4_0_fwd b4_0_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
