import Rule30.DoubleRelaySplit

/-!
The zero bank closes the station even if every eastern cell is
unspecified. The exact eastern edge of guaranteed agreement only
has to be followed for thirteen ticks.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
open Ruler Packet Plan.Packed

def alarm : Detector := ⟨9,[false,false,false,false,true],by decide⟩
def Locked (x : Row) := ∀ j≤12, x j=Balance.ink j

variable {x : Row} {r : Nat}

theorem Locked.quiet (h : Locked x) : ¬alarm.fires x := by
  intro f
  have a : x 10=false := f ⟨1,by decide⟩
  rw [h _ (by decide)] at a
  exact Bool.noConfusion a

theorem Locked.next (h : Locked x) : Locked (Rule30.step x) := by
  intro j hj
  rw [Rule30.step,h _ (by omega),h _ hj]
  by_cases e : j%2=0
  · rw [Balance.ink,Balance.ink,decide_eq_true e,decide_eq_false (by omega)]
    cases x (j+1) <;> rfl
  rw [h _ (by omega),Balance.ink,Balance.ink,Balance.ink,decide_eq_false e,
      decide_eq_true (by omega),decide_eq_true (by omega)]
  rfl

theorem Locked.many (h : Locked x) (t : Nat) : Locked (run x t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact ih.next

private def stock := Balance.slab Balance.basis 0
private def bits := join 1 55 Balance.body Contact.shard
private def stop (t : Nat) :=
  [19,19,18,18,17,17,16,16,16,16,15,14,14,13][t]?.getD (13:Nat)

private theorem template : Has stock (-35) 103 bits := by
  have a : Has stock (-35) 55 Balance.body := by
    intro i hi
    rw [stock,Balance.slab,if_pos (by unfold Contact.aim;omega),Balance.basis,if_neg (by omega),
      show ((-35:Int)+↑i+35).toNat=i by omega]
  exact a.append (m:=48) (Balance.setup Balance.upper 0).packet

private theorem edge (t : Fin 13) :
    let p := stop t.val
    let q := stop (t.val+1)
    13≤p ∧ p≤19 ∧ (q<p ∨ q=p ∧ (evolve bits t.val).testBit (35+p-t.val)=true) := by
  decide +revert +kernel

private theorem agreeWest (h : Ready x r 0) (t : Nat) (ok : t≤13) :
    ∀ j≤(stop t:Int), run x t j=run stock t j := by
  induction t with
  | zero =>
    intro j hj
    change j≤19 at hj
    rw [run,h.west _ (by unfold line;omega),run,stock,Balance.slab,if_pos (by unfold Contact.aim;omega)]
    change Balance.basis (j+512*↑(0:Nat))=Balance.basis j
    simp
  | succ t ih =>
    intro j hj
    have v := ih (by omega)
    have g := edge ⟨t,by omega⟩
    change 13≤stop t ∧ stop t≤19 ∧
      (stop (t+1)<stop t ∨ stop (t+1)=stop t ∧
       (evolve bits t).testBit (35+stop t-t)=true) at g
    rw [run,run,Rule30.step,Rule30.step,v _ (by omega),v _ (by omega)]
    by_cases e : j+1≤(stop t:Int)
    · rw [v _ e]
    have a : (evolve bits t).testBit (35+stop t-t)=true := by
      rcases g.2.2 with a|a
      · omega
      exact a.2
    rw [template.after (m:=55) t (by omega) _ (by omega),
      show (-35:Int)+t+↑(35+stop t-t:Nat)=j by omega] at a
    rw [a]
    cases run x t (j+1) <;> cases run stock t (j+1) <;> rfl

private theorem missed (t : Fin 13) :
    ¬∀ i : Fin 5, (evolve bits t.val).testBit (44+i.val-t.val)=alarm.pattern.get i := by
  decide +revert +kernel

theorem Ready.early (h : Ready x r 0) (t : Nat) (lt : t<13) :
    ¬alarm.fires (run x t) := by
  intro f
  have v : 13≤stop t := (edge ⟨t,lt⟩).1
  apply missed ⟨t,lt⟩
  intro i
  have a := template.after (m:=55) t (by omega) (44+i.val-t) (by omega)
  rw [show (-35:Int)+t+↑(44+i.val-t:Nat)=alarm.start+i.val by rw [show alarm.start=9 by rfl];omega,
    ←agreeWest h t (by omega) _ (by rw [show alarm.start=9 by rfl];omega)] at a
  exact a.trans (f i)

theorem Ready.lock (h : Ready x r 0) : Locked (run x 13) := by
  intro j hj
  rw [agreeWest h 13 (by decide) _ (by rw [show stop 13=13 by decide];omega)]
  exact Balance.calibrated (Balance.setup Balance.upper 0) _ (by omega)

theorem Ready.never (h : Ready x r 0) : ¬alarm.eventually x := by
  rintro ⟨t,f⟩
  by_cases a : t<13
  · exact h.early _ a f
  rw [show t=13+(t-13) by omega,run_add] at f
  exact (h.lock.many _).quiet f

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Split
