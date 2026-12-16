import Rule30.DoubleRelayBobbinTrackQuietAnchorFourResume

/-! A counting lemma for Boolean labels on all n-bit words.
Some coordinate separates at least the smaller color class
divided by n pairs. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false::·) ++ (words n).map (true::·)

theorem length (n : Nat) : (words n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ];omega

theorem mem (n : Nat) (w : Word) : w∈words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun x y n e => n (List.cons.inj e).2) ih,
      List.Pairwise.map _ (fun x y n e => n (List.cons.inj e).2) ih,?_⟩
    simp

abbrev Paint := Word → Bool
def side (f : Paint) (b : Bool) : Paint := fun w => f (b::w)
def mass (n : Nat) (f : Paint) := ((words n).filter f).length

theorem split (n : Nat) (f : Paint) :
    mass (n+1) f=mass n (side f false)+mass n (side f true) := by
  simp only [mass,words,List.filter_append,List.length_append]
  have a (b : Bool) (u : List Word) :
      ((u.map (b::·)).filter f).length=(u.filter (side f b)).length := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.map_cons,List.filter_cons,List.filter_cons]
      cases e : f (b::x) <;> simp [side,e] at ih ⊢ <;> exact ih
  rw [a,a]

theorem cap (n : Nat) (f : Paint) : mass n f≤2^n := by
  rw [←length]
  exact List.length_filter_le _ _

theorem complement (n : Nat) (f : Paint) :
    mass n f+mass n (fun w => !f w)=2^n := by
  induction n generalizing f with
  | zero => cases e : f [] <;> simp [mass,words,List.filter_cons,e]
  | succ n ih =>
    have a := ih (side f false)
    have b := ih (side f true)
    rw [split,split,Nat.pow_succ]
    unfold side at *
    dsimp only at *
    omega

def cross (f g : Paint) : Paint := fun w => f w ^^ g w

theorem compare (n : Nat) (f g : Paint) :
    mass n f≤mass n g+mass n (cross f g) ∧
    mass n g≤mass n f+mass n (cross f g) := by
  induction n generalizing f g with
  | zero =>
    cases a : f [] <;> cases b : g [] <;> simp [mass,words,cross,List.filter_cons,a,b]
  | succ n ih =>
    have a := ih (side f false) (side g false)
    have b := ih (side f true) (side g true)
    rw [split,split,split]
    unfold side cross at *
    dsimp only at *
    omega

def put (b : Bool) : Nat → Word → Word
  | 0,u => b::u
  | _+1,[] => [b]
  | i+1,x::u => x::put b i u

def axis (f : Paint) (j : Nat) (b : Bool) : Paint := fun u => f (put b j u)
def edges (n : Nat) (f : Paint) (j : Nat) :=
  mass (n-1) (cross (axis f j false) (axis f j true))

def total : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,q => q 0+total n (fun i => q (i+1))

theorem plus (n : Nat) (u v : Nat → Nat) :
    total n (fun i => u i+v i)=total n u+total n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih (fun i => u (i+1)) (fun i => v (i+1))]
    omega

theorem cuts (n : Nat) (f : Paint) :
    total (n+1) (edges (n+1) f)=mass n (cross (side f false) (side f true))+
      (total n (edges n (side f false))+total n (edges n (side f true))) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [total,←plus]
    congr 1
    apply congrArg (total (n+1))
    funext j
    exact split n (cross (axis f (j+1) false) (axis f (j+1) true))

theorem minority (n : Nat) (f : Paint) :
    min (mass n f) (2^n-mass n f)≤total n (edges n f) := by
  induction n generalizing f with
  | zero => have := cap 0 f;rw [total];omega
  | succ n ih =>
    have a := ih (side f false)
    have b := ih (side f true)
    have e := compare n (side f false) (side f true)
    have l := cap n (side f false)
    have r := cap n (side f true)
    rw [split,cuts,Nat.pow_succ]
    omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Axis
