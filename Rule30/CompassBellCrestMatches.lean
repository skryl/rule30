import Rule30.CompassBellCrestReader

/-!
A periodic test in the proof is run as a cell comparison by the
reader. The first hit and any finite number of further hits include
a check on every intervening row. The dates are only proof indices.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Reader
open Pulse (Word)
open Ruler (frame)
open Port (master)
open Port.Signal (size)

variable {r : Reader} {a t u P j n : Nat} {s : Test}

structure Matches (r : Reader) (s : Test) (a t u P : Nat) : Prop where
  le : t≤u
  small : u<t+P
  iff : ∀ k, s.check r.data (r.row k)=true ↔ (a+k)%P=(a+u)%P

theorem Matches.hit (e : Matches r s a t u P) :
    s.check r.data (r.row u)=true := (e.iff u).mpr rfl

theorem Matches.miss (e : Matches r s a t u P) {k : Nat} (l : t≤k) (h : k<u) :
    s.check r.data (r.row k)≠true := by
  intro g
  have f := (e.iff k).mp g
  have b := e.small
  have m := Nat.mod_lt (a+k) (by omega : 0<P)
  have w : (a+u)%P=((a+k)%P+(u-k))%P := by
    rw [Nat.mod_add_mod,show a+k+(u-k)=a+u by omega]
  rw [w] at f
  by_cases y : (a+k)%P+(u-k)<P
  · rw [Nat.mod_eq_of_lt y] at f;omega
  have z := Nat.mod_eq_sub_mod (by omega : P≤(a+k)%P+(u-k))
  rw [z,Nat.mod_eq_of_lt (by omega : (a+k)%P+(u-k)-P<P)] at f
  omega

theorem Matches.next (e : Matches r s a t u P) :
    Matches r s a (u+1) (u+P) P := by
  have := e.le
  have := e.small
  refine ⟨by omega,by omega,fun k => ?_⟩
  rw [←Nat.add_assoc,Nat.add_mod_right,e.iff]

theorem Matches.count (e : Matches r s a t u P) (q : Nat)
    (h : r.state t=⟨j,n,s,q,none⟩) :
    r.Segment t (u+P*q) j n := by
  induction q generalizing t u with
  | zero =>
    obtain ⟨f,m⟩ := r.keep h e.le (fun _ l b => e.miss l b)
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨by rw [scan,f,Job.peek];simp [e.hit],m⟩
  | succ q ih =>
    obtain ⟨f,m⟩ := r.keep h e.le (fun _ l b => e.miss l b)
    have z := ih e.next (by rw [state,f,Job.advance,if_pos e.hit])
    rw [Nat.mul_succ,show u+(P*q+P)=u+P+P*q by omega]
    refine ⟨z.atEnd,?_⟩
    intro k l b
    rcases Nat.lt_trichotomy k u with lt|rfl|gt
    · exact m _ l lt
    · rw [scan,f,Job.peek];simp
    exact z.quiet k gt b

theorem Matches.echo (e : Matches r s a t u P)
    (rows : ∀ i, r.row i=frame (master r.data) (a+i))
    (b q : Nat) (h : r.state t=⟨j,n,s,0,some (b,q)⟩) :
    r.Segment t (u+due b*(q+1)) j n := by
  obtain ⟨f,m⟩ := r.keep h e.le (fun _ l b => e.miss l b)
  have p : 0<due b := Nat.mul_pos (by decide) (Port.Signal.positive _)
  have w : Matches r (.equal b (photo r.data b (r.row u))) a (u+1) (u+due b) (due b) := by
    refine ⟨by omega,by omega,fun k => ?_⟩
    rw [Test.check,decide_eq_true_eq,rows,rows,photo_eq,←Nat.add_assoc,Nat.add_mod_right]
  have z := w.count (j:=j) (n:=n) q (by rw [state,f,Job.advance,if_pos e.hit])
  rw [Nat.mul_succ,show u+(due b*q+due b)=u+due b+due b*q by omega]
  refine ⟨z.atEnd,?_⟩
  intro k l v
  rcases Nat.lt_trichotomy k u with lt|rfl|gt
  · exact m _ l lt
  · rw [scan,f,Job.peek];simp
  exact z.quiet k gt v

theorem alignment (rows : ∀ i, r.row i=frame (master r.data) (a+i))
    {b : Nat} (lo : t≤u) (hi : u<t+size b) (div : size b ∣ a+u) :
    Matches r (.align b) a t u (size b) := by
  refine ⟨lo,hi,fun k => ?_⟩
  rw [Test.check,rows,clear_iff,Nat.mod_eq_zero_of_dvd div,Nat.dvd_iff_mod_eq_zero]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Reader
