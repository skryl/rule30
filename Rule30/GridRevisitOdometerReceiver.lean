import Rule30.GridRevisitOdometerRelay

/-!
A translated Relay pulse may arrive on either of two adjacent beats.
Five cells immediately west of it compute a chosen update at a
single common date in both cases. The phase-49 contact admits three
separately editable raw cells, including the bit to be updated.
-/
namespace Rule30.Grid.Revisit.Meter.Receiver
open HiddenTile
open Ruler (frame)
open Buffer (idlePair)
open Fir (view)

variable {x : Row} {j : Int} {t n c : Nat} {v : Low} {e : Bool}

theorem step17 (v : Low) (t : Nat) : layer v (17+t)=layer (carry v) t := by
  induction t with
  | zero => rw [Nat.add_zero,cycle,layer]
  | succ t ih =>
    rw [←Nat.add_assoc,layer,ih]
    symm
    rw [layer]
    unfold idlePair clock
    rw [show (17+t)%17=t%17 by omega]

theorem shift (a n : Nat) : layer (low a) (17*n)=code (low (a+n)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have g : carry (low a)=low (a+1) := by
      apply Fin.ext
      change (a%8+1)%8=(a+1)%8
      omega
    rw [Nat.mul_succ,Nat.add_comm,step17,g,ih,show a+1+n=a+(n+1) by omega]

theorem follow (h : Strip x (j-5) 5 (layer v c))
    (p : ∀k,k<t → Strip (frame x k) j 2 (clock false (c+k)%4)) :
    Strip (frame x t) (j-5) 5 (layer v (c+t)) := by
  induction t with
  | zero => rw [Ruler.origin,Nat.add_zero];exact h
  | succ t ih =>
    have b := ih (fun k g => p k (by omega))
    have m := Pace.join (j:=j) b (p t (by omega)) (width v (c+t))
    rw [←Nat.add_assoc,layer]
    exact m.next.trim (by decide) rfl

theorem translated (x : Row) (j : Int) (t u : Nat) (k : Int) :
    frame (view (frame x t) j) u k=frame x (t+u) (j+k) := by
  rw [Ruler.add,frame,Fir.view_run,view,frame,Int.add_assoc]

theorem entrance (a : c+t=17*n)
    (p : ∀k,k<t+17*e.toNat+9 → Strip (frame x k) j 2 (clock false (c+k)%4))
    (g : Relay.seam.On (frame x (t+17*e.toNat)) j) :
    Opening (view (frame x t) j) (!e) := by
  cases e with
  | false =>
    obtain ⟨i,b,u⟩ := g
    apply relay
    refine ⟨i,b,fun k l => ?_⟩
    rw [view,Int.zero_add]
    exact u k l
  | true =>
    have q (r : Nat) (l : r≤9) : Strip (frame (view (frame x t) j) r) 0 2 (idlePair r) := by
      intro i z
      rw [translated,Int.zero_add]
      have u := p (t+r) (by change t+r<t+17*1+9;omega) i z
      unfold idlePair clock at *
      rwa [show (c+(t+r))%17=r%17 by omega] at u
    exact ⟨fun k u => q k (by omega),q 9 (by decide)⟩

theorem binary (b : Nat) (a : c+t=17*n) (h : Strip x (j-5) 5 (layer (low b) c))
    (p : ∀k,k<t+17*e.toNat+9 → Strip (frame x k) j 2 (clock false (c+k)%4))
    (g : Relay.seam.On (frame x (t+17*e.toNat)) j) :
    frame x (t+12) (j-5)=gate (low (b+n)) (!e) := by
  have q := follow (t:=t) h (fun k z => p k (by omega))
  rw [a,shift] at q
  have b : Strip (view (frame x t) j) (-5) 5 (code (low (b+n))) := by
    intro i l
    rw [view,show j+(-5+↑i)=j-5+↑i by omega]
    exact q i l
  have z := output b (entrance a p g)
  rw [translated,show j+(-5)=j-5 by omega] at z
  exact z

def pins (h m u : Bool) := 8+h.toNat+2*m.toNat+4*u.toNat

def key (h m u : Bool) :=
  if u then 2*(!m).toNat + 4*(!h).toNat else 1 + 2*m.toNat + 4*h.toNat

set_option maxHeartbeats 3000000 in
theorem table : ∀ h m u : Bool,
    layer (low (key h m u)) 49=pins h m u ∧
    ∀e : Bool,gate (low (key h m u+32)) (!e)=(h ^^ (if m then !u else e)) := by
  decide +kernel

theorem phase49 (h m u : Bool) (w : Strip x (j-5) 5 (pins h m u))
    (p : ∀k,k<495+17*e.toNat+9 → Strip (frame x k) j 2 (clock false (49+k)%4))
    (g : Relay.seam.On (frame x (495+17*e.toNat)) j) :
    frame x 507 (j-5)=(h ^^ (if m then !u else e)) := by
  obtain ⟨f,v⟩ := table h m u
  rw [←f] at w
  exact (binary (t:=495) (c:=49) (n:=32) (e:=e) (key h m u) rfl w p g).trans (v e)

end Rule30.Grid.Revisit.Meter.Receiver
