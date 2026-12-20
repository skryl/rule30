import Rule30.LampStopOctavePorts

/-!
Reading one-hot outputs at every return of the eight-state register.
An arbitrary eventually periodic sequence of transition tables gives
one fixed pair of exteriors, shared by all eight initial states.
These ports move west. They are not a stationary alarm.
-/
namespace Rule30.LampStop.Octave.Stock
open TrackSpool.Quotient

def slots (n : Nat) := 184*n
def base (n : Nat) := -(1224*↑(slots n):Int)
def time (n : Nat) := 3552*slots n
def offset (k : Fin 8) := 3552*(8*k.val)+63
def location (n : Nat) (k : Fin 8) := base n-1224*↑(8*k.val:Nat)
def position (n : Nat) (k : Fin 8) := location n k-4
def point (x : Row) (n : Nat) (k : Fin 8) :=
  run x (time n+offset k) (position n k)
def Frame (x : Row) (g : Nat → Map) (n : Nat) (i : Fin 8) :=
  At x (seq g) (slots n) (base n) i
def walk (g : Nat → Map) (n : Nat) (i : Fin 8) : Nat → Fin 8
  | 0 => i
  | k+1 => g (n+k) (walk g n i k)
def post (f : Map) (k : Fin 8) := rest ++ bank (7-k.val) ++ compile f

theorem bank_add (n m : Nat) : bank (n+m)=bank n ++ bank m := by
  induction m with
  | zero => simp [bank]
  | succ m ih => rw [Nat.add_succ,bank,ih,List.append_assoc,bank]

theorem shape (f : Map) (k : Fin 8) : round f=bank k.val ++ .s34 :: post f k := by
  have a : bank 8=bank (k.val+1) ++ bank (7-k.val) := by
    rw [←bank_add,show k.val+1+(7-k.val)=8 by omega]
  rw [round,a,bank,post,pulse]
  simp only [List.append_assoc,List.cons_append]

theorem remaining (f : Map) (k : Fin 8) : (post f k).length=183-8*k.val := by
  rw [post,List.length_append,List.length_append,sizeBank,size,show rest.length=7 from rfl]
  omega

theorem next_slot (f : Map) (k : Fin 8) : execute (post f k) 1=f (k+1) := by
  have a := round_ok f (k+1)
  rw [shape f k,execute_append,bank_ok,(by decide : ∀k : Fin 8,k+1-k=1) k,execute] at a
  exact a

variable {g : Nat → Map} {n : Nat} {x : Row} {i : Fin 8}

theorem Frame.next (h : Frame x g n i) :
    Frame (run x (time 1)) g (n+1) (g n i) := by
  have a := take (available g n) h
  rw [sizeRound,round_ok,
    show base n-1224*↑(184:Nat)=base (n+1) by unfold base slots;omega,
    show 184*n+184=slots (n+1) by unfold slots;omega] at a
  exact a

theorem Frame.advance (h : Frame x g n i) (m : Nat) :
    Frame (run x (time m)) g (n+m) (walk g n i m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [show time (m+1)=time m+time 1 by unfold time slots;omega,run_add]
    exact ih.next

theorem Frame.tap (h : Frame x g n i) (k : Fin 8) :
    At (run x (3552*(8*k.val))) (seq g) (184*n+8*k.val) (location n k) (i-k) ∧
    Fits (seq g) (184*n+8*k.val) (.s34 :: post (g n) k) := by
  have a := available g n
  rw [shape (g n) k] at a
  have b := take a.left h
  have c := a.right
  rw [sizeBank,bank_ok] at b
  rw [sizeBank] at c
  exact ⟨b,c⟩

theorem Frame.shows (h : Frame x g n i) (k : Fin 8) :
    run x (offset k) (position n k)=decide (i=k) := by
  obtain ⟨a,b⟩ := h.tap k
  have w (r : Int) (l : r<location n k) := (a.2 r l).trans (arranged _ _ _ _ l)
  simp only [b.first] at w
  have r := Tap.shows (b:=true) a.1 w
  rw [←run_add,Bool.true_and,(by decide : ∀i k : Fin 8,decide (i-k=0)=decide (i=k)) i k] at r
  exact r

theorem read (h : Frame x g 0 i) (n : Nat) (k : Fin 8) :
    point x n k=decide (walk g 0 i n=k) := by
  have a := h.advance n
  rw [Nat.zero_add] at a
  rw [point,run_add,a.shows]

theorem Repeats.install (h : Repeats (seq g) n p) :
    ∃c : Encoding,∀i, Frame (c.row (inputBits i)) g 0 i := by
  obtain ⟨c,a⟩ := h.encoded
  refine ⟨c,fun i => ?_⟩
  have q := a (inputBits i) 0
  rw [input_ok] at q
  exact q

theorem forever (f : Map) :
    ∃c : Encoding,∀i n k,
      point (c.row (inputBits i)) n k=decide (walk (fun _ => f) 0 i n=k) := by
  obtain ⟨c,a⟩ := (periodic (g:=fun _ => f) (n:=0) (p:=1) (by decide)
    (fun _ _ => rfl)).install
  exact ⟨c,fun i => read (a i)⟩

end Rule30.LampStop.Octave.Stock
