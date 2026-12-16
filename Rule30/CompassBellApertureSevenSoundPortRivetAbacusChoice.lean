import Rule30.CompassBellApertureSevenSoundPortRivetAbacusMovie

/-! Every intervention in the comparison histories is an
actual change to a pre-existing cell. It does not disturb any
of the separately displayed zero slots. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Tally (Data unequal)
open Compass.Pulse (Word)

variable {x z : Row} {p : Data} {w : Word} {m i j t : Nat} {f : Flips} {b : Int}

theorem preceding (v : Good m) (l : j≤m) :
    Rule30.step (movie x m f (request m j-1))=admitted x m f j := by
  cases j with
  | zero =>
    have a := (requestForm v l).2.2
    rw [movie,if_pos (by omega),admitted,←run,show (request m 0-1).succ=request m 0 by omega]
  | succ j =>
    rw [(timingNext v l).1,show request m j+2064-1=request m j+2063 by omega,
      inside v (by omega) (.inl (by decide)),admitted]
    rfl

theorem edit (v : Good m) (l : j≤m) (d : Int) :
    movie x m f (request m j) d=
      (Rule30.step (movie x m f (request m j-1)) d ^^
        (decide (d=place m j+50) && f j)) := by
  rw [preceding v l,onFrame _ _ v l,chosenRow,action]
  cases h : f j <;> simp [flip,Ballot.Gate.switch]

theorem Install.changes (h : Install x p w) (v : Good w.length)
    (f : Flips) (l : j≤w.length) :
    Rule30.step (movie x w.length f (request w.length j-1)) (place w.length j+50)=
      parity (unequal p) f j ∧
    movie x w.length f (request w.length j) (place w.length j+50)=
      parity (unequal p) f (j+1) := by
  rw [preceding v l,onFrame _ _ v l,chosenRow,parity]
  exact ⟨(h.armed v f l).bit,(h.armed v f l).bitAfter _⟩

def East (x z : Row) (b : Int) := ∀i : Int,b<i → x i=z i

theorem East.run (a : East x z b) (t : Nat) :
    East (Rule30.run x t) (Rule30.run z t) (b+↑t) := by
  induction t with
  | zero => simpa using a
  | succ t ih =>
    intro i l
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem East.action (a : East x z b) {d : Int} (l : d+50≤b) (u : Bool) :
    East (Abacus.action x d u) z b := by
  intro i g
  cases u <;> simp [Abacus.action,flip,Ballot.Gate.switch,show i≠d+50 by omega,a i g]

theorem East.marks (a : East x z (sender m+↑t)) (r : Int) (v : 0≤r) :
    mark x m t i r=mark z m t i r := by
  unfold mark base
  apply a
  omega

theorem East.flags (a : East x z (sender w.length+↑t)) (l : Flags z w t) :
    Flags x w t := by
  intro i r
  obtain ⟨c,d,e,g⟩ := l i r
  exact ⟨(a.marks _ (by decide)).trans c,(a.marks _ (by decide)).trans d,
    (a.marks _ (by decide)).trans e,
    fun u h q=>(a.marks _ (by omega)).trans (g u h q)⟩

theorem safe (v : Good m) (l : j≤m) :
    East (chosenRow x m f j) (run x (request m j)) (sender m+↑(request m j)) := by
  have u (i : Nat) (g : i≤m) : place m i+50≤sender m+↑(request m i) := by
    have := near v g
    unfold sender place
    omega
  induction j with
  | zero =>
    rw [chosenRow,admitted]
    exact East.action (fun _ _=>rfl) (u _ l) _
  | succ j ih =>
    have z := (ih (by omega)).run 2064
    rw [←run_add,←(timingNext v l).1,show sender m+↑(request m j)+↑(2064:Nat)=
      sender m+↑(request m (j+1)) by rw [(timingNext v l).1];omega] at z
    exact z.action (u _ l) _

theorem Install.stored (h : Install x p w) (v : Good w.length) (f : Flips)
    (l : j≤w.length) :
    Flags (movie x w.length f (request w.length j)) w (request w.length j) := by
  rw [onFrame _ _ v l]
  have e := requestForm v l
  exact (safe v l).flags (h.flags (by unfold first;omega) e.2.1)

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
