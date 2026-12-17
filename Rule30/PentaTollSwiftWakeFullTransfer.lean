import Rule30.PentaTollSwiftWakeFullSteady

/-!
One generated-cell check reaches the higher digits as well. If
the sum was high at a return, reversing only that visit's carry
changes repeated fresh writes at all higher levels. The old
targets agree and the actual control bits differ at these writes.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
open Clock Carrier CounterSpread
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {a b c : Bool} {n j m : Nat}

theorem repeats (a b c : Bool) (n : Nat) :
    Returns (ray (seed a b c) (time n)) 29 2 8 ∧
    Returns (change a b c n) 29 2 8 := by
  constructor
  · unfold Returns
    rw [←Carrier.add,←Carrier.add,←Nat.add_assoc]
    exact (period a b c).later (by unfold time;omega)
  let q := clearInput a b c
  have h : Returns (reference a b c) 29 (time n+2) 8 :=
    (period q.1 q.2.1 q.2.2).later (by unfold time;omega)
  intro i l
  rw [preserved a b c n (2+8) (by decide) i l,preserved a b c n 2 (by decide) i l,
    ←Nat.add_assoc,h i l]

theorem persists (h : sum a b c=true) (n t : Nat) :
    ¬Agree 29 (ray (ray (seed a b c) (time n)) t) (ray (change a b c n) t) := by
  intro e
  have q := e.after (8*(t+1)-t)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le (by omega : t≤8*(t+1)),
    ←Carrier.add,show time n+8*(t+1)=time (n+(t+1)) by unfold time;omega] at q
  have v := q 29 (by decide)
  rw [(output a b c (n+(t+1))).2.2,h,Nat.add_sub_of_le (by omega : t≤8*(t+1)),(cleared a b c n t).2.2] at v
  contradiction

theorem fartherTap {x : Row} (r : Returns x 29 2 8)
    (h : Tap x (2^(m+3)) j) : 29<j := by
  have q := r.times (2^m)
  rw [show 8*2^m=2^(m+3) by rw [Nat.pow_add,Nat.mul_comm]] at q
  have e := h.outside q
  omega

theorem transfer (h : sum a b c=true) (n m : Nat) :
    let x := ray (seed a b c) (time n)
    let y := change a b c n
    let p := 2^(m+3)
    ∃ j k,m<j ∧ m<k ∧ 29<j ∧ 29<k ∧ Tap x p j ∧ Tap y p k ∧
      Recurs x y p j k (max ((j-1)*p) ((k-1)*p)) := by
  have r := (root a b c).after (time n)
  have g := changedRoot a b c n
  have l := Nat.two_pow_pos (m+3)
  obtain ⟨j,f⟩ := r.clocks l
  obtain ⟨k,u⟩ := g.clocks l
  have s := farther r f
  have v := farther g u
  obtain ⟨x,y⟩ := repeats a b c n
  have d := fartherTap x f
  refine ⟨j,k,by omega,by omega,d,fartherTap y u,f,u,?_⟩
  intro t e
  have b : (j-1)*2^(m+3)≤t := by omega
  have z : (k-1)*2^(m+3)≤t := by omega
  obtain ⟨i,p,q,w⟩ := (change_iff r g f u l b z).mpr
    (fun a => persists h n t (fun i l => a.2 i (by omega)))
  have a := w.gate f u (Nat.le_trans b p) (Nat.le_trans z p)
  exact ⟨i,p,q,a,a.switch f u (Nat.le_trans b p) (Nat.le_trans z p)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Split.Full
