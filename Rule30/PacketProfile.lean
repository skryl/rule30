import Rule30.PacketWindow

/-!
For any continuation, 83 of the 84 passes over it have fixed carries.
The last one uses a carry determined by the selected command bit.
The profile before that last decision repeats every twelve scans.
-/
namespace Rule30.Diagonal.Packets
open Packet Plan.Packed Sections
open Forward (Op Ready act packet state)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def tickKey (i : Nat) : Key :=
  match i%12 with
  | 0 | 2 | 9 => .add
  | 1 | 3 | 5 | 8 | 10 => .complement
  | _ => .reflect

def finalKey (y : Bool) : Key := if y then .reflect else .complement

def profile (y : Bool) (t : Nat) : Key := if t=311 then finalKey y else tickKey t

private def bitKey (a i : Nat) : Key :=
  classify ((evolve a i).testBit 1,(evolve a i).testBit 2)

private def accepts (y : Bool) (t a i : Nat) :=
  decide (228 ≤ t+i → bitKey a i = profile y (t+i))

private def cert (y : Bool) (t n a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (7 ≤ n) && accepts y t a 0 && accepts y t a 1 && accepts y t a 2 &&
      cert y (t+3) (n-loss ((a >>> (n-6)) &&& 63)) (evolve (a &&& ones n) 3) k

private theorem valid (c : Op) (x : Bool) :
    cert (act c x) 0 460 (join 1 456 (packet c) (state x)) 104 = true := by
  decide +revert +kernel

private theorem reads {r : Row} {j : Int} {n a i : Nat}
    (h : Has r j n a) (hn : 7≤n) (hi : i<3) :
    classify (run r i (j+i+1),run r i (j+i+2)) = bitKey a i := by
  have q := h.after (m:=3) i (by omega)
  rw [bitKey,q 1 (by decide),q 2 (by decide)]
  rfl

private theorem sound {r : Row} {j : Int} {n a t i k : Nat} {y : Bool}
    (h : Has r j n a) (ok : cert y t n a k = true) (hi : i<3*k) (lo : 228≤t+i) :
    classify (run r i (j+i+1),run r i (j+i+2)) = profile y (t+i) := by
  induction k generalizing r j n a t i with
  | zero => omega
  | succ k ih =>
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq,accepts] at ok
    obtain ⟨⟨⟨⟨hn,a₀⟩,a₁⟩,a₂⟩,q⟩ := ok
    by_cases low : i<3
    · rw [reads h hn low]
      match i with
      | 0 => exact a₀ lo
      | 1 => exact a₁ lo
      | 2 => exact a₂ lo
    let u := (a >>> (n-6)) &&& 63
    have l : loss u ≤ 6 := by
      have e : ∀ v : Fin 64, loss v.val ≤ 6 := by decide +kernel
      exact e ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
    have e := ih (i:=i-3) (h.three (m:=n-loss u) (by omega) (by change n-loss u + loss u ≤ n;omega)) q
        (by omega) (by omega)
    rw [← run_add,show 3+(i-3)=i by omega,show t+3+(i-3)=t+i by omega,
        show j+3+↑(i-3:Nat)=j+i by omega] at e
    exact e

theorem observe {r : Row} {a : Int} {x : Bool} {w : Stream} (h : Ready r a x w)
    (i : Nat) (hi : i<84) :
    classify (run r (228+i) (a-227+i),run r (228+i) (a-226+i)) =
      profile (act (w 0) x) (228+i) := by
  have v : Has r (a-456) 456 (packet (w 0)) := h.tape 0
  have m := v.append (m:=4) (b:=state x)
    (by rw [show a-456+↑(456:Nat)=a by omega]; exact h.reg)
  have e := sound m (valid (w 0) x) (i:=228+i) (by omega) (by omega)
  rwa [Nat.zero_add,show a-456+↑(228+i:Nat)+1=a-227+i by omega,
      show a-456+↑(228+i:Nat)+2=a-226+i by omega] at e

theorem Frame.profile {u : Tape} {n : Nat} {x : Bool} {w : Stream}
    (h : Frame u n x w) (i : Nat) (hi : i<84) :
    classify (powers u (i+1) (n+227)) = Packets.profile (act (w 0) x) (228+i) := by
  have e := Sweep.orbit (realized_blank u) 0 (i+1)
  rw [Nat.zero_add,realize_all] at e
  rw [← e,Sweep.physical,show i+1+(n+227)=n+(228+i) by omega,run_add,
      show (↑(n+(228+i)):Int)-2*(↑(n+227:Nat):Int)-1= -↑n-227+i by omega,
      show (↑(n+(228+i)):Int)-2*(↑(n+227:Nat):Int)= -↑n-226+i by omega]
  exact observe h.physical i hi

end Rule30.Diagonal.Packets
