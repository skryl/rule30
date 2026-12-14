import Rule30.CompassTallyLevels

/-!
One altered write can shorten a later moving scan by an unbounded
amount of physical time. The first departure is tested on two
adjacent cells of the actual spacetime diagram. This comparison
does not assume the altered row is another encoded state.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally.Board
open HeadContact (Train Stops First stops_iff)
open Pulse (Path)
open Ruler (frame add)

variable (q : Board)

def source := q.e.site-2
def distance (j : Nat) := q.e.distance (q.i+j)-2
def set (x : Row) (i : Int) : Row := fun k => if k=i then true else x k

theorem geometry (j : Nat) :
    0<q.distance j ∧ q.source-↑(q.distance j)=q.tap j ∧ q.pulse q.cap=q.source := by
  have t : 5≤q.e.distance (q.i+j) := (q.deeper j).room
  unfold distance source tap Train.ray pulse w L
  omega

theorem stop {j : Nat} {x : Row} (p : Path x (q.tap j) q.source true)
    (old : x (q.tap j)=true) :
    Stops x q.source (q.distance j) ∧ First x q.source (q.distance j/2) := by
  obtain ⟨u,v,_⟩ := q.geometry j
  have s : Stops x q.source (q.distance j) := by
    rw [stops_iff p.first u,v]
    exact ⟨fun i lo hi => p.gap i (by omega) hi,old⟩
  exact ⟨s,s.first p.first⟩

def Shortens (b j k : Nat) : Prop :=
  let r := q.tap j
  let written := q.hit q.cap b j
  let x := frame written (q.rest b j)
  let y := frame (set written r) (q.rest b j)
  written r=false ∧ x=q.row q.cap (b+2^j) ∧ x r=false ∧ y r=true ∧
    (∀ i>r, y i=x i) ∧
    frame x 1 (r-1)=x (r-1) ∧ frame y 1 (r-1)=(!y (r-1)) ∧
    Stops x q.source (q.distance k) ∧ First x q.source (q.distance k/2) ∧
    Stops y q.source (q.distance j) ∧ First y q.source (q.distance j/2)

theorem fork {b j k m : Nat} (lt : j<k) (v : b+2^j+1=2^k*(2*m+1)) :
    q.Shortens b j k := by
  have d : 2^j ∣ b+1 := by
    have e := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt lt))
      (Nat.dvd_mul_right _ (2*m+1))
    rw [←v,show b+2^j+1=b+1+2^j by omega] at e
    exact (Nat.dvd_add_iff_left (Nat.dvd_refl _)).mpr e
  let r := q.tap j
  let u := q.hit q.cap b j
  let x := frame u (q.rest b j)
  let y := frame (set u r) (q.rest b j)
  have a : x=q.row q.cap (b+2^j) := q.later (Nat.le_refl _) d
  obtain ⟨p,h⟩ := q.carry (Nat.le_refl _) v
  rw [←a,(q.geometry k).2.2] at p
  rw [←a,decide_eq_true (show (2*m+1)%2=1 by omega)] at h
  have f : q.tap k<r := q.decreasing lt
  have g : r<q.source := by
    have s := q.geometry j
    unfold r
    omega
  have z := p.gap r f g
  have w : u r=false := by
    rw [a] at z
    exact (q.reused (Nat.le_refl _) (Nat.le_refl _) d).symm.trans z
  have t := q.handoff (Nat.le_refl _) d (set u r) (by
    intro i hi
    rw [set,if_neg (show i≠r by unfold r;omega)])
  have o : y r=true := t.1.trans (by simp [set,r])
  have s (i : Int) (hi : r<i) : y i=x i := by rw [a];exact t.2.1 i hi
  have qy : Path y r q.source true :=
    ⟨g,(s _ g).trans p.first,(s _ (by omega)).trans p.second,
      fun i lo hi => (s _ lo).trans (p.gap _ (by omega) hi)⟩
  have c : frame x 1 (r-1)=x (r-1) := by
    have l : frame (q.row q.cap (b+2^j)) 1 (r-1)=
        (q.row q.cap (b+2^j) (r-1) ^^ u r) :=
      q.action (Nat.le_refl _) (Nat.le_refl _) q.limit.1 d
    rw [a,l,w,Bool.xor_false]
  have e : frame y 1 (r-1)=(!y (r-1)) := by
    have l : frame y 1 (r-1)=(y (r-1) ^^ set u r r) := t.2.2
    rw [l]
    simp [set]
  obtain ⟨l,ll⟩ := q.stop p h
  exact ⟨w,a,z,o,s,c,e,l,ll,q.stop qy o⟩

/-- The event can be reached from any installation, after any
number of ticks, with an arbitrarily large time difference. -/
theorem large {a : Nat} (h : a≤q.cap) (b j bound : Nat) :
    ∃ t n k, bound<t ∧ j<k ∧ q.distance j/2+bound<q.distance k/2 ∧
      frame (q.row a b) t=q.row q.cap n ∧ q.Shortens n j k := by
  let k := j+q.distance j+2*bound+5
  let m := bound+b+2^j+1
  let n := 2^k*(2*m+1)-(2^j+1)
  have z : 2*m+1≤2^k*(2*m+1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have p : b+bound<n := by unfold n m at *;omega
  have v : n+2^j+1=2^k*(2*m+1) := by unfold n m at *;omega
  obtain ⟨t,u,w⟩ := q.reached h b n (by omega)
  have g : j<k := by unfold k;omega
  refine ⟨t,n,k,by omega,g,?_,w,q.fork g v⟩
  have f := (q.e.bounds (q.i+k)).1
  unfold k distance at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Tally.Board
