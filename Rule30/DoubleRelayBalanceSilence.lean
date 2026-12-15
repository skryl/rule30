import Rule30.DoubleRelayBalanceStripe

/-!
Every tick before the possible report is checked. The blank gap
excludes early reports until the last five ticks before contact.
The remaining checks use only the fixed controller and marker.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Packet Plan.Packed
open Contact (aim shard)

private theorem headerTest (t : Fin 13) :
    ¬∀ i : Fin 5,
      (evolve (join 1 20 (profile true) shard) t.val).testBit (12+i.val-t.val)=alarm.pattern.get i := by
  decide +revert +kernel

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
private theorem approaching (d : Fin 5) :
    ¬∀ i : Fin 5,
      (evolve (profile true) (512-(d.val+1))).testBit (12+d.val+1+i.val)=alarm.pattern.get i := by
  decide +revert +kernel

variable {x u : Row} {r : Nat}

theorem Dock.early (h : Dock x u 0) (t : Nat) (lt : t<13) :
    ¬alarm.fires (run x t) := by
  have p : Has x 0 20 (profile true) := by
    intro i hi
    rw [h.input _ (by omega),h.header _ (by omega),show ((0:Int)+i).toNat=i by omega]
  have g : Has x 0 68 (join 1 20 (profile true) shard) := p.append (m:=48) h.packet
  intro f
  apply headerTest ⟨t,lt⟩
  intro i
  have a := g.after (m:=17) t (by omega) (12+i.val-t) (by omega)
  rw [show (0:Int)+t+↑(12+i.val-t:Nat)=alarm.start+i.val by rw [show alarm.start=12 by rfl];omega] at a
  exact a.trans (f i)

theorem Upper.top (h : Upper u) (t i : Nat) :
    (evolve (profile true) t).testBit i=frame u t (i:Int) := by
  have p : Has u 0 (i+1+2*t) (profile true) := by
    intro j _
    rw [h _ (by omega),show ((0:Int)+j).toNat=j by omega]
  rw [p.after (m:=i+1) t (by omega) i (by omega),frame]
  congr 1;omega

theorem Dock.silent (h : Dock x u r) (t : Nat) (lt : t<512*r) :
    ¬alarm.fires (run (Contact.place x r) t) := by
  intro f
  by_cases a : t+6≤512*r
  · have g := h.front.many t (by unfold aim;omega)
    have v : run (Contact.place x r) t 14=true := f ⟨2,by decide⟩
    rw [Contact.beforePlace,g.blank _ (by omega) (by unfold aim;omega)] at v
    contradiction
  let d : Fin 5 := ⟨512*r-t-1,by omega⟩
  have q : t+(d.val+1)=512*r := by dsimp [d];omega
  apply approaching d
  intro i
  have hi : i.val<5 := i.isLt
  have g := f i
  rw [Contact.beforePlace,show alarm.start=12 by rfl,h.lower.flow t _ (by unfold aim;omega),
      show 12+(i.val:Int)+512*r-t=↑(12+d.val+1+i.val:Nat) by omega,
      show t=512*(r-1)+(512-(d.val+1)) by omega,Ruler.add] at g
  exact ((h.header.many (r-1)).top _ _).trans g

theorem Dock.arrival (h : Dock x u r) :
    Dock (run (Contact.place x r) (512*r)) (frame u (512*r)) 0 := by
  have a := h.iter r (Nat.le_refl r)
  rw [Nat.sub_self] at a
  rw [Contact.posted _ _ _ (Nat.le_refl _),Nat.sub_self]
  rw [show Contact.place (frame x (512*r)) 0=frame x (512*r) by funext j;simp [Contact.place]]
  exact a

theorem Dock.before (h : Dock x u r) (t : Nat) (lt : t<512*r+13) :
    ¬alarm.fires (run (Contact.place x r) t) := by
  by_cases a : t<512*r
  · exact h.silent t a
  rw [show t=512*r+(t-512*r) by omega,run_add]
  exact h.arrival.early _ (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
