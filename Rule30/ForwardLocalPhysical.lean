import Rule30.ForwardLocalSearch
import Rule30.ForwardBounce

/-!
Live scenes at real pair positions. The time index in Desk is a
nominal strobe for the proof. The actual observation takes place
a further lag ticks later. At that instant the pair can launch
its next physical search immediately.
-/
namespace Rule30.ForwardLocal
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (data panel code budget launch)
open Queue.Echo (rows)
open Pulse (Word)
open CTS (Program)
open ForwardDelay (view)
open ForwardPulse (rail)
open ForwardDuet (distance)
open ForwardBounce (Desk Follows start coast)
open ForwardTandem (Aligned Film Cursor)

def Live (p : Program) (L : Film) (O : Nat) (a : Desk) :=
  ∃ r, Aligned p L ⟨a.time,r⟩ (O+a.time) ∧ a.lag≤lag ⟨a.time,r⟩ ∧
    a.scene=view (L a.time) a.lag (rail (-2) a.lag)

variable {p : Program} {L : Film} {O t : Nat} {a : Desk} {c : Cursor} {s : Nat}

private theorem high (h : ∀ k, L k=(panel p).stream (O+k)) (e : 0<O+t) :
    ∃ r, Aligned p L ⟨t,r⟩ (O+t) := by
  obtain ⟨r,u⟩ := ForwardTandem.present p _ e
  rw [←h] at u
  refine ⟨r,e,?_,u⟩
  intro n
  rw [h,Nat.add_assoc]

theorem follows_ray (f : Aligned p L c s) (n h : Nat) :
    frame (view (L c.time) h (rail (-2) h)) (budget (data p).length n)=
      view (L (c.time+n)) h (rail (-2) h) := by
  rw [ForwardDelay.along,Nat.add_comm,←ForwardDuet.scene f]
  funext j
  simp only [view,←Ruler.add]

theorem follows (h : ∀ k, L k=(panel p).stream (O+k)) :
    Follows O (data p).length (probe (data p).length) (Live p L O) := by
  refine ⟨probe_unique,?_,?_⟩
  · rintro ⟨t,x,n⟩ j ⟨r,f,g,v⟩ ⟨m,e⟩
    dsimp only at f g v e
    subst x
    have u := f.new e
    obtain ⟨s,z⟩ := high h (t:=t+2^j) (by have := Nat.two_pow_pos j;omega)
    have l : s<r := by
      by_cases k : r≤s
      · have i := (ForwardTandem.clear ..).mp u s k z.high.1
        have o : L (t+2^j) s=true := z.high.2.1
        rw [o] at i;contradiction
      omega
    refine ⟨_,search f g e,⟨s,z,?_,follows_ray f _ _⟩,by simp [Nat.add_assoc]⟩
    simp only [lag,distance]
    omega
  rintro a j u k ⟨r,f,g,v⟩ ⟨m,e⟩ t ⟨n,z⟩ q
  have y := f.positive
  obtain ⟨s,b⟩ := high h (t:=u) (by omega)
  have l : s≤r := by
    have w : s=(panel p).tap k := b.anchor z
    have i : r=(panel p).tap j := f.anchor e
    rw [w,i]
    rcases Nat.eq_or_lt_of_le q with i'|i'
    · rw [i'];exact Int.le_refl _
    exact Int.le_of_lt ((panel p).decreasing i')
  refine ⟨s,b,?_,?_⟩
  · simp only [coast,lag,distance] at g ⊢
    omega
  simp only [coast,v]
  have w := follows_ray f (u-a.time) a.lag
  simp only [Nat.add_sub_of_le t] at w
  exact w

theorem installed (p : Program) (w : Word) :
    let d := (data p).length
    let x := (code p).row w
    let on := Live p (rows d x) (launch 0 w)
    Follows (launch 0 w) d (probe d) on ∧ on (start d x) := by
  have h (k : Nat) :
      rows (data p).length ((code p).row w) k=(panel p).stream (launch 0 w+k) := by
    rw [rows,Queue.encoded]
    exact (panel p).clock (launch 0 w) k
  obtain ⟨s,f⟩ := high h (t:=1) (by omega)
  refine ⟨follows h,s,f,Nat.zero_le _,?_⟩
  funext i
  simp [start,ForwardDuet.entry,rows,view,rail,Ruler.origin]

end Rule30.ForwardLocal
