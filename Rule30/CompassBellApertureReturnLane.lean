import Rule30.CompassBellApertureReturnCore
import Rule30.CompassBellApertureReuse

/-!
One full turn comprises four additions, 120 Rule 30 ticks.
The high digit uses the low digit again at each addition.
Each turn ends with the initial pair at new physical sites.
-/
namespace Rule30.Watched.Control.Twelve.Stagger.Return

open Store
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse (Decision Routed)

def site (d i : Nat) : Int := 1+↑(12*d+i)

theorem read (d x i : Nat) : start d d x probe (site d i)=x.testBit i := by
  rw [start,site,launchBits,Control.right,←Nat.testBit_shiftRight,extract]

private theorem low {j d : Nat} (a : j<12*d) (x : Nat) :
    (pack d x).testBit j=(1992:Nat).testBit (j%12) := by
  have z : Match (pack d x >>> (12*(j/12))) 1992 12 :=
    Match.same (count d x (by omega))
  have e := z (j%12) (by omega)
  rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at e
  exact e

theorem edit (d x i : Nat) :
    flip (start d d x probe) (site d i)=start d d (x ^^^ 2^i) probe := by
  funext j
  rw [flip]
  by_cases b : j≤0
  · obtain ⟨r,rfl⟩ : ∃ r : Nat,j= -↑r := ⟨(-j).toNat,by omega⟩
    rw [if_neg (by unfold site;omega),start,start,launchBits,launchBits,
      Control.left,Control.left]
  obtain ⟨r,rfl⟩ : ∃r : Nat,j=1+↑r := ⟨(j-1).toNat,by omega⟩
  by_cases a : r<12*d
  · rw [if_neg (by unfold site;omega),start,start,launchBits,launchBits,
      Control.right,Control.right,low a,low a]
  obtain ⟨s,rfl⟩ : ∃ s : Nat,r=12*d+s := ⟨r-12*d,by omega⟩
  change (if site d s=site d i then !(start d d x probe (site d s))
    else start d d x probe (site d s))=start d d (x ^^^ 2^i) probe (site d s)
  rw [read,read,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i=s
  · subst i;simp
  rw [if_neg (by unfold site;omega)]
  simp [e]

def Position (s : Row) (k : Nat) (u v : Bool) :=
  ∃ x, Word x true u v ∧ s=start k k x probe

variable {s : Row} {k : Nat} {u v : Bool}

theorem Position.bits (h : Position s k u v) :
    s (site k 17)=(!u) ∧ s (site k 21)=u ∧ s (site k 22)=u ∧ s (site k 35)=v := by
  obtain ⟨x,p,rfl⟩ := h
  have m := Match.same (n:=43) p
  rw [read,read,read,read,m 17 (by decide),m 21 (by decide),m 22 (by decide),m 35 (by decide)]
  cases u <;> cases v <;> decide

theorem Position.advance (n : Nat) (h : Position s (k+n) u v) :
    Gap s (30*n) (run s (30*n)) ∧
    Position (run s (30*n)) k (Quarter.first u n) (Quarter.second u v n) := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨a,b⟩ := p.drain n k
  have g := paired a b k probe
  rw [Nat.add_comm n k] at g
  rw [g.eq]
  exact ⟨g,_,p.advance n,rfl⟩

theorem Position.next (h : Position s (k+1) u v) :
    Position (run s 30) k (!u) (v ^^ u) := by
  have e := h.advance 1
  rw [(Quarter.rotation u v 0).1,(Quarter.rotation u v 0).2,
    (Quarter.zero (!u) (v ^^ u)).1,(Quarter.zero (!u) (v ^^ u)).2] at e
  exact e.2

theorem periodic (u v : Bool) (n : Nat) :
    Quarter.first u (4*n)=u ∧ Quarter.second u v (4*n)=v := by
  cases u <;> cases v <;> simp [Quarter.first,Quarter.second] <;> omega

theorem Position.turn (n : Nat) (h : Position s (k+4*n) u v) :
    Gap s (120*n) (run s (120*n)) ∧ Position (run s (120*n)) k u v := by
  have e := h.advance (4*n)
  rw [show 30*(4*n)=120*n by omega,(periodic u v n).1,(periodic u v n).2] at e
  exact e

def altered (s : Row) (k : Nat) (u v : Bool) := flip s (site k (pin u v))

theorem Position.same (h : Position s k u v) :
    let w := altered s k u v
    w (site k 22)=u ∧ w (site k 35)=v ∧ w (site k (pin u v))=(!s (site k (pin u v))) := by
  dsimp only [altered,flip]
  rw [if_neg (by unfold site pin;split <;> omega),if_neg (by unfold site pin;split <;> omega),
    if_pos rfl]
  exact ⟨h.bits.2.2.1,h.bits.2.2.2,rfl⟩

theorem Position.reverse (h : Position s (k+4) u v) :
    let w := altered s (k+4) u v
    Gap w 120 (run w 120) ∧ Position (run w 120) k u (!v) := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨q,g⟩ := restored p k probe
  dsimp only [altered]
  rw [edit,← show invert x u v=x ^^^ 2^pin u v from rfl,g.eq]
  exact ⟨g,_,q,rfl⟩

theorem Position.route (h : Position s (4*k) u v) : Routed s (120*k+88) v := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨q,g⟩ := p.close (4*k) probe
  rw [(periodic u v k).2] at q
  rw [show 30*(4*k)=120*k by omega] at g
  exact ⟨_,q,g⟩

theorem Position.changed (h : Position s (4*(k+1)) u v) :
    Decision (altered s (4*(k+1)) u v) (120*(k+1)+88) (!v) := by
  rw [Nat.mul_succ] at h ⊢
  obtain ⟨q,g⟩ := h.reverse
  obtain ⟨w,p,t⟩ := g.route
  have e : Routed (altered s (4*k+4) u v) (120+(120*k+88)) (!v) := ⟨w,p,q.trans t⟩
  rw [show 120*(k+1)+88=120+(120*k+88) by omega]
  exact e.decision

end Rule30.Watched.Control.Twelve.Stagger.Return
