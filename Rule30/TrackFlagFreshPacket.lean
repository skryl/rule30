import Rule30.TrackFlagFreshFront

/-! A first packet has an even old-tail digit, since its row is
the actual input. Thus ten successive delivered ones cannot finish
early inside any packet. At the start of a packet the next bit is
always zero. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (body)
open TrackFlag.Slate
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {q n x k j a e : Nat} {w : Word}

def legal (z : Nat) := z/1024%2=1 → z/8%2=0

theorem evenTail (w : Word) : (body w/8%8)%2=0 := by
  cases w with
  | nil => rfl
  | cons b v =>
    rw [body,show (4+2*b.toNat+8*body v)/8=body v by cases b <;> simp <;> omega]
    cases v with
    | nil => rfl
    | cons y u => rw [body];omega

theorem genuine (r : x%radix n=body w) (k : Nat) : legal (packet n x k) := by
  have a : header n x k<8 := Nat.mod_lt _ (by decide)
  have b : upper n x k<8 := Nat.mod_lt _ (by decide)
  have c : lower n x k<8 := Nat.mod_lt _ (by decide)
  have y := (keys n k).2.2.1
  unfold legal packet
  intro g
  have d : k=0 := y.mp (by omega)
  have m : upper n x k%2=0 := by
    rw [d,upper,Nat.zero_div,Nat.pow_zero,Nat.div_one,r,Nat.zero_mod,Nat.pow_zero,Nat.div_one]
    exact evenTail _
  omega

theorem position (p : CTS.Program) (g : block q a) (b : ask a=body w)
    (d : k<side a*side a) (l : j<16) :
    let i := a+(16*k+j)
    let z := packet (side a) (ticket a) k
    (memory p q w i).index.val=j ∧ (memory p q w i).value.val=z/2^(16-j) ∧ signal i=pull z j := by
  have h := live p g b
  have f := clear (q:=q) p w a (fun _ => g.2)
  have m := bounded (side a) (ticket a) k
  have u := buffered (fun y => memory p q w (a+(16*k+y)))
    (fun y => alarm p q w (a+(16*k+y))) m (aligned h f (by omega)) (by
      intro y v
      have t := h (16*k+y) (by unfold span;omega)
      rw [wire,show (16*k+y)/16=k by omega,show (16*k+y)%16=y by omega] at t
      simpa only [Nat.add_assoc] using t) l
  refine ⟨u.2.1,u.2.2.1,?_⟩
  have y := stable g (i:=16*k+j) (by change 16*k+j<16*(side a*side a);omega)
  rw [y.2.2.2.2.1,wire,show (16*k+j)/16=k by omega,show (16*k+j)%16=j by omega]

theorem contents (p : CTS.Program) (g : matchAt q w e) :
    let s := memory p q w e
    ∃z,z<4096 ∧ legal z ∧ s.value.val=z/2^(16-s.index.val) ∧ signal e=pull z s.index.val := by
  obtain ⟨a,b,l,h⟩ := cover g.1
  have u : e-a<width a := by omega
  have t : ask a=body w := (stable b u).2.2.2.1.symm.trans (by rw [Nat.add_sub_of_le l];exact g.2)
  change e-a<16*(side a*side a) at u
  let k := (e-a)/16
  let j := (e-a)%16
  have d : k<side a*side a := by unfold k;omega
  have y := position p b t d (show j<16 from Nat.mod_lt _ (by decide))
  dsimp only at y ⊢
  rw [show a+(16*k+j)=e by unfold k j;omega] at y
  rw [y.1]
  exact ⟨_,bounded _ _ _,genuine t k,y.2⟩

def streak (i : Nat) (s : Pipe p) := s.index.val=0 ∨ 2^i ∣ s.value.val+1

theorem tenth (p : CTS.Program) (g : matchAt q w e) (r : streak 9 (memory p q w e))
    (t : signal e=true) : (memory p q w e).index.val=15 := by
  let s := memory p q w e
  obtain ⟨z,b,y,u,h⟩ := contents p g
  have v : s.value.val=z/2^(16-s.index.val) := u
  have m : pull z s.index.val=true := h.symm.trans t
  have k : s.index.val≠0 := by
    intro f
    rw [pull,f,decide_eq_true_eq] at m
    omega
  have f : 512 ∣ s.value.val+1 := r.resolve_left k
  have l : 13≤s.index.val := by
    by_cases c : s.index.val≤12
    · have x : s.value.val<2^(s.index.val-4) := Pocket.compact ..
      have a : s.value.val<256 := Nat.lt_of_lt_of_le x
        (Nat.pow_le_pow_right (by decide : (2:Nat)>0) (by omega : s.index.val-4≤8))
      omega
    omega
  change s.index.val=15
  unfold legal at y
  rcases (show s.index.val=13 ∨ s.index.val=14 ∨ s.index.val=15 by omega) with d|d|d
  · rw [d] at v;omega
  · rw [d] at v;omega
  exact d

end Rule30.TrackPairRead.Fresh
