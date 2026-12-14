import Rule30.Quad.GliderHops

/-! A fixed prefix converts the conjunction launcher's four-ray
marker to the 23-ray command pulse. The conversion completes in
181 ticks. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

private def approach : Hops :=
  [(5,3),(4,3),(5,2),(3,3),(5,2),(4,3),(4,3),(5,2),(3,3),(3,3),(4,2),(4,4),
   (4,2),(5,3),(3,3),(6,3),(4,4),(3,2),(4,4),(4,4),(3,2),(3,3),(6,5),(5,2),
   (3,3),(4,3),(5,3),(3,3),(6,2),(4,3),(4,3),(5,3),(4,4),(5,3),(6,5),(3,3),
   (5,3),(6,5),(5,3),(5,3),(6,2),(3,2)]

set_option maxRecDepth 12000 in
private theorem leadChecked :
    ticks approach=181 ∧ walk 23 token 3 259 (join 1 255 lead 4) approach=true := by
  decide +kernel

private theorem guideCheck (i : Fin 46) :
    agree 255 (update 1 (join 1 255 (guide i.val) (rail i.val))) (guide (i.val+1))=true := by
  decide +revert +kernel

variable {x : Row} {j : Int} {t : Nat} {q : Bool}

theorem guideEdge (h : Has x j 255 (guide t)) : Has x j 2 (sync (3+t)) := by
  intro i hi
  rw [sync,show guide (181+(3+t))=guide t by unfold guide;rw [show (181+(3+t))%46=t%46 by omega],
    Nat.testBit_and,show (3:Nat).testBit i=true by
      rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> decide]
  simpa only [Bool.and_true] using h i (by omega)

theorem stepGuide (h : Has x j 255 (guide t)) (k : Has x (j+255) 2 (rail t)) :
    Has (frame x 1) j 255 (guide (t+1)) := by
  apply (after (h.append k) 1 (m:=255) (by decide)).replace (Nat.le_refl _)
  have a := guideCheck ⟨t%46,Nat.mod_lt _ (by decide)⟩
  simpa only [guide,rail,Nat.mod_mod,Nat.mod_add_mod,evolve] using a

theorem guided (h : Has x j 255 (guide 0)) (k : Clock x (j+255) 0) : Feed x j 3 := by
  intro t
  apply guideEdge
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add]
    have a := k t
    rw [Nat.zero_add] at a
    exact stepGuide ih a

theorem enter (h : Has x j 255 (guide 0)) (k : Entry x (j+255) q) :
    Clear x j 3 181 ∧ Port (frame x 181) j q := by
  cases q with
  | false =>
    have a := guided h k
    refine ⟨fun s _ => a s,?_⟩
    intro s
    rw [←add,sync_eq (u:=3+(181+s)) (by omega)]
    exact a (181+s)
  | true =>
    have a : Has x j 255 lead := h.replace (Nat.le_refl _) (by decide +kernel)
    obtain ⟨b,c⟩ := walked (a.append k) leadChecked.2
    rw [leadChecked.1] at b c
    exact ⟨b,c⟩

end Rule30.Quad.Glider.Transfer
