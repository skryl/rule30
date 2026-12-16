import Rule30.ForwardLoomBobbinCubicInput

/-! After the first original sweep the delayed and undelayed tag systems have identical bits and cursor, indefinitely. The data-site list of the compiler is unchanged. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000
set_option Elab.async false

variable {ι : Type}
def labels (w : List (Input ι)) := w.filterMap fun i => match i with
  | .bit _ => none
  | .site x => some x

def sites (b : Board ι) := labels (b.map Pin.wire)

theorem sites.add (a b : Board ι) : sites (a++b)=sites a++sites b := by
  simp [sites,labels]

theorem sites.fixed (w : Tape) : sites (onWire (.bit true) w : Board ι)=[] := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [onWire,List.map_cons,←onWire]
    exact ih

theorem sites.socket (n : Nat) (p : Pin ι) : sites (Cubic.socket n p)=labels [p.wire] := by
  rw [Cubic.socket,sites.add,sites.add,sites.fixed,sites.fixed,List.nil_append,List.append_nil]
  rfl

theorem sites.delay (n : Nat) (b : Board ι) : sites (Cubic.delay n b)=sites b := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    rw [Cubic.delay,List.flatMap_cons,←Cubic.delay,sites.add,ih,sites.socket,
      show labels [p.wire]=sites [p] from rfl,←sites.add]
    rfl

theorem sameSites (n : Nat) (w : List (Input ι)) : sites (prepare n w)=labels w := by
  have h (r : Digit) : sites (pins r w)=labels w := by
    induction w generalizing r with
    | nil => rfl
    | cons p w ih =>
      rw [pins,show (⟨r,p⟩:Pin ι)::pins (r+1) w=[⟨r,p⟩]++pins (r+1) w from rfl,
        sites.add,ih]
      cases p <;> rfl
  rw [prepare,sites.add,finish,sites.fixed,List.append_nil,sites.delay,h]

def date (σ : ι → Bool) (n : Nat) (w : List (Input ι)) := stamp (install σ n w) (n+2)

theorem rawPhase (σ : ι → Bool) (n : Nat) (w : List (Input ι)) :
    phase (date σ n w)=phase w.length := by
  have h := congrArg State.write (installed σ n w)
  rw [read,scan.write,show (0:Digit)=phase 0 from rfl,scan.write,Nat.zero_add,raw,List.length_map] at h
  rw [date,stamp]
  exact h

theorem copy (σ : ι → Bool) (n : Nat) (w : List (Input ι)) :
    line source (install σ n w) (date σ n w)=line source (raw σ w) w.length := by
  have h := produced (raw σ w) 0
  rw [Nat.zero_add,show line source (raw σ w) 0=raw σ w from rfl,
    show (raw σ w).length=w.length from List.length_map _] at h
  rw [date,stamp,produced,installed,h]
  rfl

theorem continued (σ : ι → Bool) (n : Nat) (w : List (Input ι)) (k : Nat) :
    line source (install σ n w) (date σ n w+k)=line source (raw σ w) (w.length+k) :=
  follows (rawPhase σ n w) (copy σ n w) k

theorem equivalent (σ : ι → Bool) (n : Nat) (w : List (Input ι)) :
    (∃t,line source (install σ n w) t=[]) ↔ ∃t,line source (raw σ w) t=[] := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨w.length+t,?_⟩
    rw [←continued σ n,Nat.add_comm]
    exact blank _ t _ h
  rintro ⟨t,h⟩
  refine ⟨date σ n w+t,?_⟩
  rw [continued,Nat.add_comm]
  exact blank _ t _ h

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit.Cubic
