module

public import CyclicHanoi.CertRay0

@[expose] public section

namespace CyclicHanoi

-- E0
theorem ray0_table :
    reduceDist (modelMatrix (rays 0)) (rays 0).z = modelMatrix (paramStep (rays 0)) :=
  CertRay0.exactDistances

end CyclicHanoi
