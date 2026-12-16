import Rule30.PentaPostAges
import Rule30.PentaShadeUniversal
import Rule30.PentaReedUniversal

/-! Simultaneous raw obstructions on the three zero-start readers,
including the Shade family with its arbitrary additional word. -/
namespace Rule30.Penta.Post.Beat
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Chime (device)
open Rhythm (tape control)

theorem shade (q : Panel) (w z : List Bool) :
    Loaded q (Shade.row q w z) w.length := by
  exact ⟨⟨_,rfl⟩,Shade.flag q w z⟩

def Installed (d : List Bool) (y : Nat) (x : Row) :=
  x=(Veil.Boot.code d).row (tape y) ∨
  x=(Veil.Boot.code d).row (reed y) ∨
  ∃z,x=(Shade.code d z).row (tape y)

theorem lengthy (d : List Bool) (y : Nat) (x : Row) (h : Installed d y x) :
    ∃m,y<m ∧ Loaded (device d) x m := by
  rcases h with rfl|rfl|⟨z,rfl⟩
  · rw [Veil.Boot.raw]
    exact ⟨_,Rhythm.large y,flags _ _⟩
  · rw [Veil.Boot.raw]
    exact ⟨_,runs y,flags _ _⟩
  rw [Shade.compile]
  exact ⟨_,Rhythm.large y,shade _ _ _⟩

theorem all (s : List (List Bool × Int)) :
    ∃B,∀y≥B,(¬Two.CM.Terminates Two.CM.example3 (control y)) ∧
      ∀d i,(d,i)∈s → ∀x,Installed d y x → Noisy x i := by
  let pairs := s.map (fun p => (device p.1,p.2))
  obtain ⟨B,h⟩ := menu pairs
  refine ⟨B,?_⟩
  intro y l
  refine ⟨Rhythm.live y,?_⟩
  intro d i e x r
  obtain ⟨m,u,g⟩ := lengthy d y x r
  exact h m (by omega) _ i (List.mem_map.mpr ⟨(d,i),e,rfl⟩) x g

theorem false_breaks (d : List Bool) (i : Int) :
    ∃B,∀y≥B, ∀x,Installed d y x → ∀p,0<p → ∀T,∃t,T≤t ∧ run x (t+p) i≠run x t i := by
  obtain ⟨B,h⟩ := all [(d,i)]
  exact ⟨B,fun y l x g => unsettled ((h _ l).2 _ _ (by simp) x g)⟩

theorem external (d : List Bool) (y : Nat) :
    (¬Veil.detects (device d) ((Veil.Boot.code d).row (tape y))) ∧
    (¬Reed.detects Fixed.source (device d) ((Veil.Boot.code d).row (reed y))) ∧
    ∀z,¬Shade.detects (device d) ((Shade.code d z).row (tape y)) := by
  have h := Rhythm.live y
  exact ⟨fun g => h ((Veil.universal _ _ _).mp g),
    fun g => h ((Reed.universal _ _ _).mp g),fun z g => h ((Shade.universal _ _ _ _).mp g)⟩

end Rule30.Penta.Post.Beat
