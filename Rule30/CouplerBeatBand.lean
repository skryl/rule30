import Rule30.CouplerBeat

/-! Six-site projections. Every tick permits both values of the
bit just beyond the projection, independently at each tick. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

def states : Bool → Nat → Nat
  | false,0 => 0x8000000080
  | false,1 => 0x200020000000200
  | false,2 => 0x8000800080008000
  | false,3 => 0x2000200020002
  | false,4 => 0x404000404000004
  | false,5 => 0x80088080000880
  | false,6 => 0x200020202020202
  | false,7 => 0x4404400444004004
  | false,8 => 0x44044440040444
  | true,0 => 0x80000000800000
  | true,1 => 0x2000000020000
  | true,2 => 0x800000008000000
  | true,3 => 0x20000000200
  | true,4 => 0x4000400040000000
  | true,5 => 0x800000008
  | true,6 => 0x20002000000020
  | true,7 => 0x1000100000101000
  | true,8 => 0x80008000800080
  | _,_ => 0

def Band (x : Row) (a : Int) (u : Bool) (t : Nat) :=
  (∀i<a-1,run x t i=clock a t i) ∧ (states u t).testBit (word (run x t) (a-1) 6)=true

variable {u : Bool}

theorem load (h : Ready x a) (d : x (a+3)=u) : Band x a u 0 := by
  refine ⟨fun i l => (h i (by omega)).trans (by simp [clock]),?_⟩
  have q : ∀v : Fin 64,
      v.val.testBit 0=bit (-1) → v.val.testBit 1=bit 0 →
      v.val.testBit 2=bit 1 → v.val.testBit 3=bit 2 →
      (states (v.val.testBit 4) 0).testBit v.val=true := by decide +kernel
  have r := q ⟨word x (a-1) 6,short ..⟩
  dsimp only at r
  rw [word_bit _ _ (show 0<6 by decide),word_bit _ _ (show 1<6 by decide),
    word_bit _ _ (show 2<6 by decide),word_bit _ _ (show 3<6 by decide),
    word_bit _ _ (show 4<6 by decide),show a-1+↑(4:Nat)=a+3 by omega,d,
    h _ (by omega),h _ (by omega),h _ (by omega),h _ (by omega)] at r
  exact r (by congr 1;omega) (by congr 1;omega) (by congr 1;omega) (by congr 1;omega)

set_option maxHeartbeats 2500000 in
theorem checked : ∀u : Bool,∀j : Fin 8,∀w : Fin 128,
    (states u j.val).testBit (w.val%64)=true →
    w.val.testBit 0=bit (-1+10*(j.val:Int)) ∧
    (states u (j.val+1)).testBit
      (driven w.val (bit (-2+10*(j.val:Int)))%64)=true := by decide +kernel

theorem advance (h : Band x a u t) (l : t<8) :
    run x t (a-1)=clock a t (a-1) ∧ Band x a u (t+1) := by
  have q := checked u ⟨t,l⟩ ⟨word (run x t) (a-1) 7,short ..⟩
    (by dsimp only;rw [show (64:Nat)=2^6 from rfl,crop];exact h.2)
  dsimp only at q
  have b : run x t (a-1)=clock a t (a-1) := by
    rw [clock,show a-1-a=(-1:Int) by omega]
    simpa only [word_bit _ _ (show 0<7 by decide),Int.natCast_zero,Int.add_zero] using q.1
  refine ⟨b,?_,?_⟩
  · intro i d
    rw [run,←next,step,step,h.1 _ (by omega),h.1 _ d]
    by_cases r : i+1=a-1
    · rw [r,b]
    rw [h.1 _ (by omega)]
  rw [run,show a-1=a-2+1 by omega,Center.Masks.word_next,h.1 _ (by omega),clock,
    show a-2-a=(-2:Int) by omega,show a-2+1=a-1 by omega]
  exact q.2

theorem reached (h : Ready x a) (d : x (a+3)=u) (e : t≤8) : Band x a u t := by
  induction t with
  | zero => exact load h d
  | succ t ih => exact (advance (ih (by omega)) e).2

theorem steady (h : Ready x a) (e : t<8) :
    run x t (a-1)=clock a t (a-1) :=
  (advance (reached h rfl (by omega : t≤8)) e).1

theorem read (h : Ready x a) : run x 8 (a-1)=x (a+3) := by
  have q : ∀u : Bool,∀w : Fin 64,(states u 8).testBit w.val=true → w.val.testBit 0=u :=
    by decide +kernel
  have e := q _ ⟨word (run x 8) (a-1) 6,short ..⟩ (reached h rfl (by decide : 8≤8)).2
  dsimp only at e
  rwa [word_bit _ _ (show 0<6 by decide),Int.natCast_zero,Int.add_zero] at e

theorem restore (h : Ready x a) (v : x (a+3)=true) : Ready (run x 8) a := by
  have d := reached h v (by decide : 8≤8)
  intro i l
  by_cases e : i<a-1
  · rw [d.1 i e,clock]
    exact same (by omega)
  let j : Fin 4 := ⟨(i-(a-1)).toNat,by omega⟩
  have jp : j.val=(i-(a-1)).toNat := rfl
  have q : ∀w : Fin 64,(states true 8).testBit w.val=true →
      ∀r : Fin 4,w.val.testBit r.val=bit (r.val-1) := by decide +kernel
  have g := q ⟨word (run x 8) (a-1) 6,short ..⟩ d.2 j
  dsimp only at g
  rw [word_bit _ _ (by have := j.isLt;omega),show a-1+↑j.val=i by omega,
    show (j.val:Int)-1=i-a by omega] at g
  exact g

end Rule30.Coupler.Beat
