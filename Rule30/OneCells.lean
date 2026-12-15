import Rule30.OneSerial

/-! A framed row is traversed in decreasing site order. The first
two bits of the first row seed a two-bit inverse on the next row.
No old payload is buffered. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open Plan (Target)
open ForwardTandem (High)

def cells (x : Row) (j : Int) : Nat → Word
  | 0 => []
  | m+1 => x j::cells x (j-1) m

theorem length (x : Row) (j : Int) (m : Nat) : (cells x j m).length=m := by
  induction m generalizing j <;> simp [cells, *]

def inverse (b c : Bool) : Word → Word
  | [] => []
  | y::ys =>
    let a := y ^^ (b || c)
    a::inverse a b ys

theorem bit (x : Row) (j : Int) :
    frame x 1 j=(x j ^^ (x (j+1) || x (j+2))) := by
  simp only [frame,run,Rule30.step,localRule,Int.natCast_one,Int.add_sub_cancel]
  rw [show j+1+1=j+2 by omega]

theorem recover (x : Row) (j : Int) (m : Nat) :
    inverse (x (j+1)) (x (j+2)) (cells (frame x 1) j m)=cells x j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [cells,inverse,bit,cells]
    have e : ∀ a b : Bool, ((a ^^ b) ^^ b)=a := by decide
    simp only [e]
    have h := ih (j-1)
    rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at h
    rw [h]

theorem trim (x : Row) (j : Int) (m : Nat) :
    (cells x j (m+1)).dropLast=cells x j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [cells,cells,cells]
    have h := ih (j-1)
    rw [cells] at h
    exact congrArg (List.cons (x j)) h

theorem initial_run (x : Row) (j k : Int) (m : Nat) (h : k≤j) (b : j<k+↑m)
    (a : x k=true) (z : ∀ i, k<i → i≤j → x i=false) :
    runLength (cells x j m)=(j-k+1).toNat := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    by_cases e : k=j
    · subst j;simp [cells,runLength,a]
    rw [cells,runLength,z _ (by omega) (by omega),if_neg (by decide),
      ih _ (by omega) (by omega) (fun i u v => z i u (by omega))]
    omega

theorem load (x : Row) (k : Int) (m : Nat) (h : High x k) (e : (-2-k).toNat≤m) :
    runLength (cells x (-3) m)=(-2-k).toNat := by
  obtain ⟨a,b,c⟩ := h
  rw [initial_run x _ k _ (by omega) (by omega) b (fun i l u => c _ l (by omega))]
  omega

structure Line where
  far : Bool
  near : Bool
  contents : Word

def line (x : Row) (m : Nat) : Line := ⟨x (-1),x (-2),cells x (-3) m⟩

def listen {p : Target} (f : Bool) (a b : Line) (s : State p) :=
  serial f a.contents (inverse a.near a.far b.contents.dropLast.dropLast) s

theorem listen_eq {p : Target} (f : Bool) (x : Row) (m : Nat) (s : State p) :
    listen f (line x m) (line (frame x 1) (m+2)) s=
      applyOne f (if f then runLength (cells x (-3) m) else 0) m s := by
  have y := recover x (-3) m
  change inverse (x (-2)) (x (-1)) (cells (frame x 1) (-3) m)=_ at y
  simp only [listen,line,trim,y,twice,length]

end Rule30.One
