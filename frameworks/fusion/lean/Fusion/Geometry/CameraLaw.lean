module

public import Fusion.Geometry.PlateDecoder
public import Fusion.Geometry.ExactFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Imaging

theorem camera_space : CameraSpaceTarget := by
  intro T hr
  obtain ⟨ψ,hψ,hx⟩ := frame_decoder hr
  refine ⟨recovery_pos T,ψ,hψ,?_⟩
  intro F ht
  refine ⟨ideal_unit ht,Rig.exact_camera hr F,?_,?_⟩
  · intro P hp
    refine ⟨exact_frame hr hp,hx F P hp,?_⟩
    intro ε ρ D _ _ hu hn
    rw [← hx F P hp]
    exact ⟨send_unit hψ hu,send_near (recovery_pos T) hψ hn⟩
  intro ε ρ P _ _ hp
  refine ⟨image_unit hr ht hp,?_⟩
  intro D _ hn M L f hM hf hg
  have he := hn M L f hM hf (Or.inl rfl)
  rw [mul_zero,add_zero] at he
  exact (abs_sub_le _ (tally (Imaging.image T F P) f) _).trans
    (add_le_add he (image_cost hr hp hf hg))

end Fusion.Geometry
