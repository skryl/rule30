import Rule30.CouplerCompactResult

namespace Rule30.TrackFront.Period
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot)
open Coupler.Wicket.Compact (Loop)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 450000

/-! A record of a column sufficient for reconstruction to its
west. Code 0 denotes a high center, 1 denotes 01 and 2 denotes
00. In a legal trace symbol 1 cannot be followed by symbol 2. -/

def room : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => (2*(room n).1+(room n).2,(room n).1+(room n).2)

def letter (a b : Bool) : Nat := if a then 0 else if b then 1 else 2
def trace (r : Nat → Row) (i : Int) (t : Nat) := letter (r t i) (r t (i+1))

def Legal (f : Nat → Nat) (n : Nat) :=
  (∀j<n,f j≤2) ∧ (∀j,j+1<n → f j=1 → f (j+1)≠2)

def serial : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f =>
    let v := serial n (fun k => f (k+1))
    if f 0=0 then v else if f 0=1 then (room n).1+v
      else (room n).1+(room n).2+v

variable {n : Nat} {f g : Nat → Nat}

theorem Legal.next (h : Legal f (n+1)) : Legal (fun k => f (k+1)) n :=
  ⟨fun j v => h.1 _ (by omega),fun j v => h.2 _ (by omega)⟩

theorem size (h : Legal f n) : serial n f<(room n).1 ∧
    ((0<n → f 0≠2) → serial n f<(room n).2) := by
  induction n generalizing f with
  | zero => simp [serial,room]
  | succ n ih =>
    have u := ih h.next
    have v : f 0=1 → serial n (fun k => f (k+1)) < (room n).2 :=
      fun r => u.2 (fun l => h.2 0 (by omega) r)
    have l := h.1 0 (by omega)
    rw [room,serial]
    dsimp only
    split
    · omega
    split <;> omega

theorem unique (h : Legal f n) (k : Legal g n) (e : serial n f=serial n g) :
    ∀j<n,f j=g j := by
  induction n generalizing f g with
  | zero => intro j d;omega
  | succ n ih =>
    have a := size h.next
    have b := size k.next
    have u : f 0=1 → serial n (fun j => f (j+1)) < (room n).2 :=
      fun r => a.2 (fun l => h.2 0 (by omega) r)
    have v : g 0=1 → serial n (fun j => g (j+1)) < (room n).2 :=
      fun r => b.2 (fun l => k.2 0 (by omega) r)
    have c := h.1 0 (by omega)
    have d := k.1 0 (by omega)
    rw [serial,serial] at e
    have w : f 0=g 0 ∧ serial n (fun j => f (j+1))=serial n (fun j => g (j+1)) := by
      (repeat' split at e) <;> omega
    intro j l
    cases j with
    | zero => exact w.1
    | succ j => exact ih h.next k.next w.2 j (by omega)

end Rule30.TrackFront.Period
