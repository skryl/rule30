import Rule30.LampSteerLogic
import Rule30.LampSteerTiming
import Rule30.LampSteerLength

/-!
A stationary five-cell detector for all three-input Boolean functions.
Its first hit time varies with a branch chosen by the evolving memory.
The program and the input never specify a testing time.
-/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

def First (u : Row) (t : Nat) := Clear u t ∧ pattern.fires (run u t)

variable (g : Op) (a : Input) (high : Nat)

theorem beforeTurn : Clear (board g a high) (11*rounds g a high) := by
  intro t ht
  apply intact (19+25*↑t)
  intro i l
  rw [←Quick.Seven.Library.Steer.run_wall]
  exact untouched (j:=19) (fun k _ => (prepared _ _).head.rail k (by omega))
    (fun r le => (decision g a high).2.2.1 r (by omega)) i (by omega)

theorem positive (on : answer g a=true) :
    (rounds g a high = 30 ∧ First (board g a high) 581) ∨
    (rounds g a high = 36 ∧ First (board g a high) 695) := by
  have p := landingPrefix g a high on
  have h := passes g a high (i:=rounds g a high) (Nat.le_refl _)
  have f := beforeTurn g a high
  by_cases long : rounds g a high = 36
  · rw [long] at p h f
    refine .inr ⟨long,Clear.add (m:=11*36) (n:=299) f (longClear h p),?_⟩
    rw [show (695:Nat)=11*36+299 by decide,run_add]
    exact longReturn h p
  have short : rounds g a high = 30 := by
    have e := early g a high long
    rw [on] at e
    rw [branch] at long ⊢
    exact (show ∀ u v : Bool, true=(!u) →
      (if u then 29 else if v then 36 else 30) ≠ 36 →
      (if u then 29 else if v then 36 else 30) = 30 by decide) _ _ e long
  rw [short] at p h f
  refine .inl ⟨short,Clear.add (m:=11*30) (n:=251) f (shortClear h p),?_⟩
  rw [show (581:Nat)=11*30+251 by decide,run_add]
  exact shortReturn h p

theorem spatial : pattern.eventually (board g a high) ↔ answer g a=true := by
  constructor
  · intro hit
    exact (accepts g a high).mp (sound (prepared 19 _) (by decide) hit)
  intro on
  rcases positive g a high on with p|p
  · exact ⟨581,p.2.2⟩
  exact ⟨695,p.2.2⟩

theorem silent (off : answer g a=false) : ∀ t, ¬pattern.fires (run (board g a high) t) :=
  fun t f => Bool.noConfusion (off.symm.trans ((spatial g a high).mp ⟨t,f⟩))

theorem realizes (f : Input → Bool) :
    pattern.eventually (board (compile f) a high) ↔ f a=true := by
  rw [spatial,←accepts (compile f) a high,computes]

/-- The first positive time is genuinely data-dependent, even at a
fixed opcode, whenever the function accepts two distinct inputs. -/
theorem bothDates (p : ∃ i j : Input, i ≠ j ∧ answer g i=true ∧ answer g j=true) :
    (∃ i, First (board g i high) 581) ∧ (∃ j, First (board g j high) 695) := by
  obtain ⟨⟨i,x,h⟩,j,y,k⟩ := sameResult g high true p
  refine ⟨⟨i,?_⟩,j,?_⟩
  · rcases positive g i high x with q|q
    · exact q.2
    exact False.elim (h q.1)
  rcases positive g j high y with q|q
  · exact False.elim ((by decide : (36:Nat)≠30) (k.symm.trans q.1))
  exact q.2

/-- Shorter contiguous patterns on the protected side even occur on
every rejecting input, independently of the choice of program. -/
theorem minimal (off : answer g a=false) (d : Detector) (len : d.pattern.length≤4)
    (side : d.start+↑d.pattern.length≤1) : ∃ t<137, d.fires (run (board g a high) t) := by
  apply tooShort (prepared 19 _) (by decide) _ d len side
  change ¬ heard (board g a high)
  rw [accepts,off]
  decide

end Rule30.LampSteer
