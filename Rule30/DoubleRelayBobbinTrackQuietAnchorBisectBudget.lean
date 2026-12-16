import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectWidth

/-! A finite transcript. Replacing any number of complete cubes
outside the transcript cannot change the resulting phase,
the two marked fields or their paired label set. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square
open TrackReturn (bisect finds)
set_option Elab.async false

def queries (v : Nat → Bool) : Nat → Nat → List Nat
  | 0,_ => []
  | t+1,x =>
    let m := x+2^t
    m::queries v t (if v m then x else m)

theorem rounds (v : Nat → Bool) (t x : Nat) : (queries v t x).length=t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [queries,List.length_cons,ih]

theorem trace {t x : Nat} {v w : Nat → Bool} (h : ∀i∈queries v t x,v i=w i) :
    bisect v t x=bisect w t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [queries] at h
    have e := h (x+2^t) List.mem_cons_self
    have u := ih (x:=if v (x+2^t) then x else x+2^t)
      (fun i l => h i (List.mem_cons_of_mem _ l))
    rw [bisect,bisect,←e]
    cases a : v (x+2^t) <;> rw [a] at u <;> exact u

def first (n d q : Nat) (f : Nat → Paint) :=
  (queries (pulse n d f) q 0).map fun i => 2*d*i

def later (n r u : Nat) (f : Nat → Paint) :=
  (queries (gap n f u) r 0).map fun i => min i u

def tests (n d q r : Nat) (f : Nat → Paint) :=
  let j := start n d q f
  let u := index n d f j
  let i := whereAt n d q r f
  [0,j,j+d,i]++first n d q f++later n r u f

def queriesAt (n d q r p : Nat) (f : Nat → Paint) :=
  fast n d q r p f :: tests n d q r f

theorem count (n d q r p : Nat) (f : Nat → Paint) :
    (queriesAt n d q r p f).length=q+r+5 := by
  simp [queriesAt,tests,first,later,rounds]

variable {n d q r p : Nat} {f g : Nat → Paint}

theorem firstAgree (h : Same n (f 0) (g 0))
    (s : ∀i∈first n d q f,Same n (f i) (g i)) :
    start n d q f=start n d q g := by
  apply congrArg (fun z => 2*d*z)
  apply trace
  intro i l
  have e := s _ (List.mem_map.mpr ⟨i,l,rfl⟩)
  rw [pulse,pulse,localBit h e,localBit h h]

theorem laterAgree {u : Nat} (h : Same n (f 0) (g 0))
    (s : ∀i∈later n r u f,Same n (f i) (g i)) :
    bisect (gap n f u) r 0=bisect (gap n g u) r 0 := by
  apply trace
  intro i l
  have e := s _ (List.mem_map.mpr ⟨i,l,rfl⟩)
  rw [gap,gap,localTest h e]

theorem phaseAgree (p : Nat) (s : ∀i∈tests n d q r f,Same n (f i) (g i)) :
    fast n d q r p f=fast n d q r p g := by
  let j := start n d q f
  let u := index n d f j
  have h := s 0 (by simp [tests])
  have b := firstAgree h (d:=d) (q:=q) (fun i l => s i (by simp [tests,l]))
  have a := localTest h (s j (by simp [tests,j]))
  have c := localTest h (s (j+d) (by simp [tests,j]))
  have v : index n d f j=index n d g j := by rw [index,index,a,c]
  have t := laterAgree h (r:=r) (u:=u) (fun i l => s i (by simp [tests,u,j,l]))
  have e : whereAt n d q r f=whereAt n d q r g := by
    simp only [whereAt,←b,localTest h h]
    rw [←v]
    exact congrArg (fun k => if verify n g 0 then k+1 else 0) t
  have x := (localGate (s (whereAt n d q r f) (by simp [tests]))).1
  rw [fast,fast,←e,adjust,adjust,x]

theorem sufficient (s : ∀i∈queriesAt n d q r p f,Same n (f i) (g i)) :
    let i := fast n d q r p f
    let v := gate n (f i)
    i=fast n d q r p g ∧ v=gate n (g i) ∧
    labels n (f i) v.j v.k v.a v.b=labels n (g i) v.j v.k v.a v.b := by
  have h := s _ List.mem_cons_self
  exact ⟨phaseAgree p (fun i l => s i (List.mem_cons_of_mem _ l)),
    (localGate h).2,sameLabels h _ _ _ _⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
