import Rule30.BobbinRelayRailTwentyThreeStrikeHead

/-! The same three words on the parallel rays and on the single moving path. The three-word choice is independent of a simultaneous operation on the first three pins. Reading only the selected subword would still require knowing the sparse indices. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def report (a : Data) (t i : Nat) :=
  (viewAt a t (230*i),viewAt a t (230*i+1),viewAt a t (230*i+2))

variable {a : Data} {i t : Nat} {b c d : Bool}

theorem report_eq (h : triple a i t b c d) (e : matchAt a t i) :
    report a t i=(a i ^^ b,a i ^^ c,a i ^^ d) := by
  have g (v : Nat) (l : v≤2) : viewAt a t (230*i+v)=pins 0 (t+v) a i :=
    (actual _ _ _ l).trans (e v l)
  exact Prod.ext ((g 0 (by decide)).trans h.1)
    (Prod.ext ((g 1 (by decide)).trans h.2.1) ((g 2 (by decide)).trans h.2.2))

theorem report_late (a : Data) (l : t+2≤19*i) :
    report a t i=(a i ^^ pattern t,a i ^^ pattern (t+1),a i ^^ pattern (t+2)) := by
  exact Prod.ext (calm a (show 0≤2 by decide) l)
    (Prod.ext (calm a (show 1≤2 by decide) l) (calm a (show 2≤2 by decide) l))

theorem broadcast (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool)
    (a x y z : Data) (n : Nat) :
    ∃s,∀m,let t := s+clockSize (depth n)*m
      Three.applies t p q r ∧ ∀i<n,
        let j := depth (i+1)
        report a t j=(x i,y i,z i) ∧
          (pins 0 t a j,pins 0 (t+1) a j,pins 0 (t+2) a j)=(x i,y i,z i) := by
  let twist := fun (u : Data) i => a (depth (i+1)) ^^ u i
  obtain ⟨s,h⟩ := twoViews p q r (twist x) (twist y) (twist z) n
  refine ⟨s,fun m => ⟨(h m).1,?_⟩⟩
  intro i l
  obtain ⟨g,e⟩ := (h m).2 a i l
  have f (a b : Bool) : (a ^^ (a ^^ b))=b := by cases a <;> cases b <;> rfl
  have v := report_eq g e
  simp only [twist,f] at v
  simp only [triple,twist,f] at g
  exact ⟨v,Prod.ext g.1 (Prod.ext g.2.1 g.2.2)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
