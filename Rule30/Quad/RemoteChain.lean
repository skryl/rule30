import Rule30.Quad.RemoteActive

/-!
A sequence of actual sample sites at successively larger locations.
The branch at the next location sees the previous site's value, even
after a single replacement at the earlier location. The fixed alarm
at the original site observes the undelayed sequence. The comparison
acts on the delayed gates only.
-/
namespace Rule30.Quad.Remote.Store
set_option exponentiation.threshold 512
open Fresh (assign)

def depth (r i : Nat) := r+(i+1)*272+14
def place (r i : Nat) := 2^depth r i
def date (r i : Nat) := place r i+tick i
def position (r i : Nat) : Int := ↑(place r i)+1
def gap (r i : Nat) := place r (i+1)-place r i

theorem beyond (r i : Nat) : r+i<place r i := by
  have q : depth r i<place r i := Nat.lt_two_pow_self
  unfold depth at q;omega

private theorem growth (r i : Nat) :
    place r (i+1)=place r i*2^272 := by
  rw [place,place,show depth r (i+1)=depth r i+272 by unfold depth;omega,Nat.pow_add]

theorem forward (r i : Nat) : place r i<place r (i+1) := by
  rw [growth]
  have p := Nat.mul_lt_mul_of_pos_left (show 1<2^272 by decide)
    (show 0<place r i by unfold place;exact Nat.two_pow_pos _)
  rwa [Nat.mul_one] at p

theorem schedule (r i : Nat) :
    date r i+(gap r i+242)+30=date r (i+1) := by
  have := forward r i
  unfold gap date tick
  omega

def siteRow (x : Row) (r i : Nat) := run x (date r i)
def setSite (x : Row) (r i : Nat) (v : Bool) :=
  assign (siteRow x r i) (position r i) v

variable {x y : Row} {a r i : Nat}

theorem visit (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) :
    Active (view (siteRow x r i) (place r i)) (run x (tick i) 1) :=
  ordinary_active (n:=i+1) (m:=depth r i) s b (Nat.le_refl _) i (by omega)

theorem sample (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) :
    run x (date r i) (position r i)=run x (tick i) 1 :=
  (visit s b i).data

theorem unedited (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) :
    setSite x r i (run x (tick i) 1)=siteRow x r i := by
  funext j
  rw [setSite,assign]
  split
  · subst j;exact (sample s b i).symm
  rfl

theorem single (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) (j : Int) :
    setSite x r i (!run x (tick i) 1) j≠siteRow x r i j ↔ j=position r i := by
  by_cases e : j=position r i
  · simp [setSite,assign,e,siteRow,sample s b]
  simp [setSite,assign,e]

private theorem align (b : ∀ j>↑r, x j=false) (i : Nat) (v : Bool) :
    Same (view (setSite x r i v) (place r i)) (issue (run x (i*272)) v) (-250) := by
  have h := ordinary_window x b (i:=i) (n:=i+1) (m:=depth r i) (by omega) (Nat.le_refl _)
  intro k hk
  rw [view,setSite,issue,assign,assign,position]
  by_cases e : k=1
  · rw [e,if_pos rfl,if_pos rfl]
  rw [if_neg (by omega),if_neg e,←run_add]
  exact h _ hk

private theorem boundary (b : ∀ j>↑r, x j=false) (i : Nat) (v : Bool) :
    ∀ j>(r:Int)+↑(date r i), setSite x r i v j=false := by
  intro j hj
  rw [setSite,assign,if_neg (by unfold position;unfold date tick at hj;omega)]
  exact blank _ _ b _ j hj

private theorem lift (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) (v : Bool)
    (q : Nat) :
    Active (view (run (setSite x r i v) (place r i*q)) (↑(place r i)+↑(place r i*q))) v := by
  apply activity (s.future i) (fun _ => v) 0
  intro k hk
  have start := align b i v k hk
  have e (n : Nat) :
      run (setSite x r i v) (place r i*n) (↑(place r i)+↑(place r i*n)+k) =
        setSite x r i v (↑(place r i)+k) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      let l : Int := (r:Int)+↑(date r i)
      let j := l-(↑(place r i)+k)
      have short : j<↑(depth r i) := by
        unfold j l date depth tick
        omega
      have p := Cascade.prefix_period (setSite x r i v) l (boundary b i v)
        (depth r i) (place r i*n) j short
      change Cascade.frame _ l (place r i*n+place r i) j=Cascade.frame _ l (place r i*n) j at p
      rw [Cascade.frame,Cascade.frame,←Nat.mul_succ,
        show l+↑(place r i*(n+1))-j=↑(place r i)+↑(place r i*(n+1))+k by unfold j;omega,
        show l+↑(place r i*n)-j=↑(place r i)+↑(place r i*n)+k by unfold j;omega,ih] at p
      exact p
  exact (e q).trans start

theorem next_read (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) (v : Bool) :
    Active (view (run (setSite x r i v) (gap r i)) (place r (i+1))) v := by
  have e : gap r i=place r i*(2^272-1) := by
    rw [gap,growth,Nat.mul_sub,Nat.mul_one]
  have p : (↑(place r (i+1)):Int)=↑(place r i)+↑(gap r i) := by
    have := forward r i
    unfold gap
    omega
  rw [p,e]
  exact lift s b i v _

theorem next_gate (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) (v : Bool) :
    Choice (view (run (setSite x r i v) (gap r i+242)) (place r (i+1))) v := by
  have q := (next_read s b i v).choice
  rwa [view_run,←run_add] at q

theorem physical (s : State x a) (b : ∀ j>↑r, x j=false) (i : Nat) :
    Choice (view (run x (date r (i+1)-30)) (place r (i+1)))
      (run x (date r i) (position r i)) := by
  have h := next_gate s b i (run x (tick i) 1)
  rw [unedited s b,siteRow,←run_add,show date r i+(gap r i+242)=date r (i+1)-30 by
    have := schedule r i;omega] at h
  rw [sample s b]
  exact h

end Rule30.Quad.Remote.Store
