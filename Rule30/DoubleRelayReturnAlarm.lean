import Rule30.DoubleRelayReturn

/-!
A common detector receives a west-moving head from X or a returning
east-moving defect. Every comparison includes all earlier ticks.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
open Ruler Packet Plan.Packed

def alarm : Detector := ⟨9,[true,true,false,true],by decide⟩
def First (x : Row) (n : Nat) :=
  alarm.fires (run x n) ∧ ∀ t<n, ¬alarm.fires (run x t)

variable {x u : Row} {k r y t : Nat} {b : Int}

theorem same (d : Rightmost x u b) (a : b<9) : alarm.fires x ↔ alarm.fires u := by
  constructor
  · intro e i
    rw [←d.2 _ (by rw [show alarm.start=9 by rfl];omega)]
    exact e i
  intro e i
  rw [d.2 _ (by rw [show alarm.start=9 by rfl];omega)]
  exact e i

theorem report (d : Rightmost x u 9) (s : Split.Locked u) : alarm.fires x := by
  intro i
  by_cases e : i.val=0
  · rw [show i=⟨0,by decide⟩ by apply Fin.ext;exact e]
    change x 9=true
    have p := d.1
    rw [s _ (by decide)] at p
    cases h : x 9
    · exact False.elim (p h)
    rfl
  have hi : i.val<4 := i.isLt
  have z : ∀ i : Fin 4, i.val≠0 → Balance.ink (alarm.start+i.val)=alarm.pattern.get i := by decide
  rw [d.2 _ (by rw [show alarm.start=9 by rfl];omega),s _ (by rw [show alarm.start=9 by rfl];omega)]
  exact z i e

theorem quiet (s : Split.Locked x) : ¬alarm.fires x := by
  intro e
  have g : x 9=true := e ⟨0,by decide⟩
  rw [s _ (by decide)] at g
  exact Bool.noConfusion g

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem approaching (d : Fin 10) :
    ¬∀ i : Fin 4, (evolve (profile true) (512-(d.val+1))).testBit
      (9+d.val+1+i.val)=alarm.pattern.get i := by
  decide +revert +kernel

theorem Open.silent (h : Open x k (r+1) (y+1)) (t : Nat) (lt : t<512) :
    ¬alarm.fires (run x t) := by
  obtain ⟨u,g,d⟩ := h
  rw [same (d.after t) (by unfold back;omega)]
  intro f
  by_cases p : t+11≤512*(y+1)
  · have a : run u t 9=true := f ⟨0,by decide⟩
    rw [(g.main.front _ (by omega)).2 _ (by omega) (by unfold Split.line;omega)] at a
    contradiction
  let j : Fin 10 := ⟨512-t-1,by omega⟩
  have q : t+(j.val+1)=512 := by dsimp [j];omega
  apply approaching j
  intro i
  have hi : i.val<4 := i.isLt
  have v := f i
  rw [show alarm.start=9 by rfl,g.main.lower _ _ (by unfold Split.line;omega),
      Split.bank,Contact.beforePlace,
      show 9+(i.val:Int)+512*↑(y+1:Nat)-t=↑(9+j.val+1+i.val:Nat) by omega,
      show t=512-(j.val+1) by omega] at v
  exact ((Balance.loaded (y+1)).top _ _).trans v

private theorem arrive (w : Nat) (e : w=1 ∨ w=3) (i : Fin 4) :
    (evolve (join 1 22 0 w) 11).testBit i.val=alarm.pattern.get i := by
  rcases e with rfl|rfl <;> decide +revert +kernel

theorem Open.strict (h : Open x k 0 (y+1)) : First x 11 := by
  obtain ⟨u,g,d⟩ := h
  constructor
  · rw [same (d.after 11) (by unfold back;omega)]
    have z : Has u (-2) 22 0 := by
      intro i hi
      rw [Nat.zero_testBit,g.main.blank _ (by omega) (by unfold Split.line;omega)]
    have a : ∃ w, Has u 20 4 w ∧ (w=1 ∨ w=3) := by
      rcases g.head with p|p
      · exact ⟨_,p,Or.inl rfl⟩
      exact ⟨_,p,Or.inr rfl⟩
    obtain ⟨w,p,e⟩ := a
    intro i
    have v := (z.append (m:=4) p).after (m:=4) 11 (by decide) i.val i.isLt
    exact v.symm.trans (arrive w e i)
  intro t lt
  rw [same (d.after t) (by unfold back;omega)]
  intro f
  have a : run u t 9=true := f ⟨0,by decide⟩
  rw [(g.main.front _ (by omega)).2 _ (by omega) (by unfold Split.line;omega)] at a
  contradiction

set_option maxHeartbeats 4000000 in
private theorem lowTable (w : Fin 32) (t : Fin 13) :
    ¬∀ i : Fin 4,
      (evolve (join 1 55 Balance.body w.val) t.val).testBit (44+i.val-t.val)=alarm.pattern.get i := by
  decide +revert +kernel

theorem early (h : Split.Ready x r 0) (t : Nat) (lt : t<13) : ¬alarm.fires (run x t) := by
  let w : Fin 32 := ⟨pack (fun i => x (20+i)) 5,pack_lt _ _⟩
  have a : Has x (-35) 55 Balance.body := by
    intro i hi
    rw [h.west _ (by unfold Split.line;omega),Split.bank,Contact.place,
        show (-35:Int)+i+512*↑(0:Nat)= -35+i by omega]
    change _=Balance.basis _
    rw [Balance.basis,if_neg (by omega),show ((-35:Int)+↑i+35).toNat=i by omega]
  have b : Has x 20 5 w.val := by intro i hi;simp [w,pack_bit,hi]
  intro f
  apply lowTable w ⟨t,lt⟩
  intro i
  have v := (a.append (m:=5) b).after (m:=48-t) t (by omega) (44+i.val-t) (by omega)
  rw [show (-35:Int)+t+↑(44+i.val-t:Nat)=alarm.start+i.val by rw [show alarm.start=9 by rfl];omega] at v
  exact v.trans (f i)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Return
