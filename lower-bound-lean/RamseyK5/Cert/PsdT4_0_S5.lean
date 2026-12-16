module

public import RamseyK5.Cert.PsdT4_0
public import RamseyK5.Cert.PsdT4_0_S3

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_0_psd_s5 : checkKroneckerPsdSlice 64 272 21455972 64 288230376151711744 8 272 170 34 b4_0_fwd b4_0_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
