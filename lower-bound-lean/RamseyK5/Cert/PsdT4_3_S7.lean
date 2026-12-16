module

public import RamseyK5.Cert.PsdT4_3
public import RamseyK5.Cert.PsdT4_3_S5

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_3_psd_s7 : checkKroneckerPsdSlice 64 272 47509988 64 288230376151711744 8 272 238 34 b4_3_fwd b4_3_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
