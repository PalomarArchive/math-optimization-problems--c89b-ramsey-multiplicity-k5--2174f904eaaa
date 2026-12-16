module

public import RamseyK5.Cert.PsdT4_4
public import RamseyK5.Cert.PsdT4_4_S1

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_4_psd_s3 : checkKroneckerPsdSlice 64 272 68402459 64 288230376151711744 8 272 102 34 b4_4_fwd b4_4_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
