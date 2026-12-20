import Rule30.BobbinRelayRailCountEdit

/-!
Arbitrary instruction streams and their periodic exteriors. The all
increase instruction stream is exactly the literal period-14 wave.
A finite number of resets changes only a finite patch of it.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

theorem fillLocalMany {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i) (t : Trace)
    (i : Nat) (l : i<n) : fillTrace t x i=fillTrace t y i := by
  induction t generalizing i with
  | nil => exact h _ l
  | cons a t ih => exact fillLocal ih a i l

theorem blockLocal {x y : Tape} {n : Nat} (h : ∀ i<n,x i=y i) (b : Bool)
    (i : Nat) (l : i<n+1) : block b x i=block b y i := by
  have p (j : Nat) (hj : j<n) : panel b x j=panel b y j := by
    simp only [panel,Rec.concat]
    split
    · rfl
    split
    · rfl
    exact h _ (by omega)
  simp only [block,Rec.concat]
  split
  · rfl
  exact fillLocalMany p _ _ (by omega)

def unroll (f : Program) (j : Nat) : Nat → Tape
  | 0 => stock
  | k+1 => block (f j) (unroll f (j+1) k)

def feed (f : Program) (j : Nat) : Tape := fun i => unroll f j (i+1) i

theorem stable (f : Program) (j k m i : Nat) (l : i<k) (h : k≤m) :
    unroll f j k i=unroll f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m => exact blockLocal (n:=k) (fun r hr => ih _ _ r hr (by omega)) _ _ l

theorem expose (f : Program) (j : Nat) :
    feed f j=block (f j) (feed f (j+1)) := by
  funext i
  change unroll f j (i+1) i=_
  apply blockLocal (n:=i) (by intro r hr;exact (stable f (j+1) (r+1) i r (by omega) hr).symm)
  omega

theorem equal {f g : Program} {j k : Nat} (h : ∀ i,f (j+i)=g (k+i)) :
    feed f j=feed g k := by
  have e (n : Nat) : unroll f j n=unroll g k n := by
    induction n generalizing j k with
    | zero => rfl
    | succ n ih =>
      rw [unroll,unroll,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i;exact congrFun (e (i+1)) i

theorem full : probe stock=stock := by
  apply agree (filled (joinRepeats (joinRepeats (repeating 0xc3d) wave28 28)
    (port true) 4) (start8 true)) (repeating 0xc3d)
  decide +kernel

theorem natural : block true stock=stock := by
  rw [block,show instruction true stock=stock from full]
  apply agree (joinRepeats (repeating 0xc3d) wave28 28) (repeating 0xc3d)
  decide +kernel

theorem constant (j : Nat) : feed (fun _ => true) j=stock := by
  have a (n : Nat) : unroll (fun _ => true) j n=stock := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [unroll,ih,natural]
  funext i;exact congrFun (a (i+1)) i

theorem farFill (t : Trace) (x : Tape) (i : Nat) (h : 2*t.length≤i) :
    fillTrace t x i=steps x t.length i := by
  induction t generalizing i with
  | nil => rfl
  | cons q t ih =>
    rw [List.length_cons] at h ⊢
    exact fillWindow (n:=2*t.length) (by omega) ih q

theorem far (b : Bool) (s : Tape) (i : Nat) (hi : 16≤i) :
    block b s (60+i)=steps s 8 i := by
  have a (j : Nat) (_ : 0≤j) : panel b s (32+j)=s j := by
    simp only [panel,Rec.concat,if_neg (show ¬32+j<4 by omega),
      if_neg (show ¬32+j-4<28 by omega),show 32+j-4-28=j by omega]
  rw [block,Rec.concat,if_neg (by omega),show 60+i-28=32+i by omega,instruction,
    farFill _ _ _ (by change 2*8≤_;omega)]
  exact shifted a 8 i hi

theorem distance (f : Program) (j k i : Nat) (h : 16*k≤i) :
    feed f j (60*k+i)=steps (feed f (j+k)) (8*k) i := by
  induction k generalizing j i with
  | zero => simp [steps]
  | succ k ih =>
    rw [show 60*(k+1)+i=60+(60*k+i) by omega,expose f j,far _ _ _ (by omega),
      show 8*(k+1)=8*k+8 by omega,steps_add,show j+(k+1)=j+1+k by omega]
    exact shifted (m:=16*k) (ih (j+1)) 8 _ (by omega)

theorem patch {f g : Program} {k : Nat} (e : ∀ j≥k,f j=g j) (i : Nat) (h : 76*k≤i) :
    feed f 0 i=feed g 0 i := by
  have t : feed f (0+k)=feed g (0+k) := equal (fun _ => e _ (by omega))
  rw [show i=60*k+(i-60*k) by omega,distance _ _ _ _ (by omega),t,
    distance _ _ _ _ (by omega)]

theorem background {f : Program} {k : Nat} (e : ∀ j≥k,f j=true) (i : Nat)
    (h : 76*k≤i) : feed f 0 i=stock i :=
  (patch (g:=fun _ => true) e i h).trans (congrFun (constant 0) i)

theorem period {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i,f (j+k+i)=f (j+i)) :
    ∃ b p,0<p ∧ b+p≤2^(76*k) ∧ Repeats (feed f j) b p := by
  have t : feed f (j+k)=feed f j := equal cycle
  rw [show 76*k=60*k+2*(8*k) by omega]
  apply Rec.recurrence (by omega)
  intro i hi
  rw [distance _ _ _ _ (by omega),t]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
