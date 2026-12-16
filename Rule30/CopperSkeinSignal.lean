import Rule30.CopperSkeinStep

/-! Two raw cells show the effect of the flip at the very next logical instruction. -/
namespace Rule30.Copper.Skein
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

open Weft (Script)

theorem extra (k : Nat) : count 0 (k+1)=count (count 0 k) 1 := by
  have g (p l : Nat) : count p (l+1)=count (count p l) 1 := by
    induction l generalizing p with
    | zero => rfl
    | succ l ih =>
      exact ih (Weft.next p)
  exact g _ _

theorem delay (u : Script) (f : Command) :
    tick (u.length+1)=tick u.length+78*(padded (count 0 u.length) [f]).length := by
  have x := Weft.size (count 0 u.length) [f]
  rw [List.length_singleton] at x
  rw [tick,tick,extra,←x,Nat.mul_add]

theorem surface (u : Script) (g : 0<u.length) (f : Command) (v : Script)
    (a : Bool) (h : u.foldl applyTo .first=pin a) :
    let y := demo u (f::v) (tick (u.length+1))
    let i := place (u++f::v).length (u.length+1)
    y (i+4)=decide (f (pin (!a))=.first) ∧ y (i+6)=decide (f (pin (!a))=.second) := by
  obtain ⟨r,e⟩ := starts u g f []
  let w := padded (count (count 0 u.length) 1) v
  have d := displayed (padded 0 u) r w a (by rw [Weft.effect];exact h)
  dsimp only at d ⊢
  have z : Op.swap::r++w=padded (count 0 u.length) (f::v) := by
    rw [←e]
    exact (Weft.concat (count 0 u.length) [f] v).symm
  have c := coordinate (u++[f]) v
  rw [List.append_assoc,List.singleton_append,List.length_append (as:=u) (bs:=[f]),List.length_singleton,extra] at c
  have o := coordinate u (f::v)
  unfold front at o
  rw [z,←Weft.concat,tip,o,←e,Weft.effect,Weft.strip] at d
  rw [demo,altered,delay u f,if_neg (by omega),Nat.add_sub_cancel_left]
  unfold w at d
  rw [c] at d
  exact d

end Rule30.Copper.Skein
