import Rule30.CopperTwillDecode

/-! On a legal pass only a broadcast can leave a high carry. Site 2 reports exactly a high broadcast. The one-cell carry edit reverses this verdict. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

open DoubleRelay.Bobbin
variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

def broadcast (w : List α) :=
  if Track.kind c w=.broadcast then w.any c.flag else false

theorem reset (w : List α) (h : Track.Ready c w) : acc (flag c) w=false := by
  have eq (v : List α) (f : ∀x∈v,c.kind x=Track.kind c w) :
      acc (flag c) v=if Track.kind c w=.prefix then
        decide (Track.count c v%2=1) else false := by
    induction v with
    | nil => simp [acc,Track.count]
    | cons x v ih =>
      rw [consAcc,ih (fun y e => f y (List.mem_cons_of_mem _ e)),flag,f _ List.mem_cons_self]
      cases e : Track.kind c w <;> cases b : c.flag x <;> simp [Track.count,b]
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not];omega
  rw [eq _ h.2.1]
  split
  · rename_i g;rw [h.2.2.1 g];rfl
  rfl

theorem pulse (w : List α) (h : Track.Ready c w) (e : Bool) :
    let r := trace a c w e
    let t := date (width (plan a c) w.length)+15
    (Skein.report r ↔ (broadcast c w ^^ e)=true) ∧
    ((broadcast c w ^^ e)=true → Skein.first r t) ∧
    ((broadcast c w ^^ e)=false → ¬Skein.report r) := by
  let p := plan a c
  have g : ∀q,(scan p w).foldl applyTo (pin q)=pin q := by
    intro q;rw [applyScan,show acc p.put w=false from reset c w h,Bool.xor_false]
  have b : (leadIn p w).foldl applyTo .first=pin (broadcast c w) := by
    rw [preload];exact congrArg pin (collected c w h)
  have z :
      (pin (broadcast c w ^^ e)=.first → Skein.first (trace a c w e) (date (width p w.length)+15)) ∧
      (pin (broadcast c w ^^ e)≠.first → ¬Skein.report (trace a c w e)) := by
    cases e
    · have y := Weft.vertical (agenda p w) .first
      rw [total,agenda,List.foldl_append,b,g] at y
      rw [Bool.xor_false];exact y
    have m : scan p w≠[] := by
      obtain ⟨x,u,d⟩ := List.exists_cons_of_ne_nil h.1
      simp [d,scan,lines]
    obtain ⟨f,v,d⟩ := List.exists_cons_of_ne_nil m
    have y := Skein.arm (leadIn p w) (by rw [size];omega) f v _ b
    dsimp only [Skein.demo] at y
    rw [←d,g,←agenda,total,size] at y
    rw [Bool.xor_true]
    change (_ → Skein.first (marked (agenda p w) _) _) ∧ (_ → ¬Skein.report (marked (agenda p w) _))
    rw [marked,total]
    exact y
  dsimp only
  generalize (broadcast c w ^^ e)=k at z ⊢
  cases k
  · have q := z.2 (by decide)
    exact ⟨iff_of_false q (by decide),fun g => by contradiction,fun _ => q⟩
  have q := z.1 rfl
  exact ⟨iff_of_true ⟨_,q.1⟩ rfl,fun _ => q,fun x => by contradiction⟩

end Rule30.Copper.Twill
