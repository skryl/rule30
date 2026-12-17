import Rule30.TrackBrakeErase

/-! The three measured cells and a causal test on the generated carrier.
No intervention is used to operate the array. The second row in each
test differs by the single carrier cell at the current time. -/
namespace Rule30.TrackBrake

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2600000

def watch (x : Row) (a : Int) (t : Nat) :=
  (run x t (a+3-t),run x t (a+31-t),run x t (a+39-t))

def cut (x : Row) (a j : Int) := if j=a+3 then false else x j

def Zone (x : Row) (a : Int) (H : Nat) (b : Bool) (h : Nat) :=
  ∀ j : Int,-2*H-16≤j → j<40 → x (a+j)=lane b (release h) j

variable {x : Row} {a : Int} {b : Bool} {H h k : Nat}

theorem transfer {y : Row} {t : Nat}
    (e : ∀j : Int,-2*t≤j → j<40 → x (a+j)=y j) :
    watch x a t=read (view y t) := by
  change (view x t (a+3),view x t (a+31),view x t (a+39))=_
  rw [cone (a:=a) (j:=3) (y:=y) (fun i l u => e i (by omega) (by omega)),
    cone (a:=a) (j:=31) (y:=y) (fun i l u => e i (by omega) (by omega)),
    cone (a:=a) (j:=39) (y:=y) (fun i l u => e i (by omega) (by omega))]
  rfl

theorem Zone.observe (q : Zone x a H b h) (l : clock k≤H) :
    watch x a (clock k)=record (pulse b h k) (phase k) := by
  rw [transfer (y:=lane b (release h)) (fun i g u => q i (by omega) u),exact_lane]

theorem Zone.before (q : Zone x a H b h) (l : clock (k+1)≤H) (u : clock (k+1)≤release h)
    (j : Int) (m : -168≤j) (r : j<40) :
    run x (clock k) (a-clock k+j)=digit (state b (phase k)) j := by
  rw [show a-clock k+j=a+j-clock k by omega]
  change view x (clock k) (a+j)=_
  rw [←running b k j (by omega)]
  apply cone
  intro i g f
  rw [show clock (k+1)=clock k+84 by unfold clock;omega] at l u
  rw [q _ (by omega) (by omega),simple _ _ _ (by omega)]

theorem notched (p : Bool) (j : Int) :
    digit (state true p ^^^ 8) j=
      if j=3 then false else digit (state true p) j := by
  by_cases e : j=3
  · subst j;cases p <;> rfl
  rw [if_neg e,digit,digit,Nat.testBit_xor,show (8:Nat)=2^3 by decide,
    Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

theorem cut_words (p : Bool) :
    iterate (state true p ^^^ 8) 84 % 2^40=0x614cad3a13 := by
  decide +revert +kernel

theorem cut_read (p : Bool) :
    read (view (digit (state true p ^^^ 8)) 84)=(false,false,false) := by
  have q : Holds (digit (state true p ^^^ 8)) 40 (state true p ^^^ 8) := fun _ _ => rfl
  have e := q.after 84
  rw [cut_words] at e
  rw [read,e 3 (by decide),e 31 (by decide),e 39 (by decide)]
  rfl

theorem Zone.intervention (q : Zone x a H true h)
    (l : clock (k+1)≤H) (u : k+1≤2*h+1) :
    watch x a (clock k)=record true (phase k) ∧
    watch x a (clock (k+1))=record true (phase (k+1)) ∧
    watch (cut (run x (clock k)) (a-clock k)) (a-clock k) 84=(false,false,false) := by
  have l₀ : clock k≤H := by unfold clock at *;omega
  rw [q.observe l₀,q.observe l,show pulse true h k=true by simp [pulse,show k≤2*h+1 by omega],
    show pulse true h (k+1)=true by simp [pulse,u]]
  refine ⟨rfl,rfl,?_⟩
  rw [←cut_read (phase k)]
  apply transfer
  intro j g v
  rw [cut,notched,q.before l (by unfold release clock;omega) _ (by omega) v]
  simp only [Int.add_right_inj]

end Rule30.TrackBrake
