module

public import CyclicHanoi.CertRay1

@[expose] public section

namespace CyclicHanoi

-- E1
theorem ray1_table :
    reduceDist (modelMatrix (rays 1)) (rays 1).z = modelMatrix (paramStep (rays 1)) :=
  CertRay1.exactDistances

end CyclicHanoi
