module

public import RamseyK5.Cert.PsdT4_5
public import RamseyK5.Cert.PsdT4_5_S1

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_5_psd_s3 : checkKroneckerPsdSlice 64 272 32712519 64 288230376151711744 8 272 102 34 b4_5_fwd b4_5_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
