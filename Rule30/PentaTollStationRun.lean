import Rule30.PentaTollStationTime

/-! Matching the abstract bit stream to the physical line by
strong induction. The line is defined on rows alone. The mode
schedule and its verification do not supply it any bits. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Chart (Pair)
set_option Elab.async false

abbrev Cards := Nat → Card
abbrev Values := Nat → Pair
def prog (c : Cards) : Program := fun k => (c k).slot
def data (c : Cards) (v : Values) (k : Nat) := (c k).mode.addr (v k)
def answer (c : Cards) (v : Values) (k : Nat) := (c k).mode.echo (v k)
def mark (c : Cards) (v : Values) (k : Nat) := (c k).mode.alarm (v k)
def input (l : Line) (c : Cards) (v : Values) (k : Nat) :=
  if l.due k then answer c v (l.sender k) else false

structure Valid (l : Line) (c : Cards) (v : Values) : Prop where
  admit : ∀k,(c k).Admit (input l c v k) (v k)
  next : ∀k,(c k).dest (v k)=data c v (k+1)

structure Visit (l : Line) (x : Row) (c : Cards) (v : Values) (k : Nat) : Prop where
  installed : Ready (l.base x k) (prog c) k (data c v k)
  base : l.base x k (-1)=(c k).bit
  command : l.play x k (-1)=(c k).mode.pin (v k)
  tap : run (l.play x k) 8 (-1)=answer c v k
  departure : Boarding (drift (l.play x k) 10270 (-4740)) (supply (prog c) (k+1))
    (data c v (k+1))
  next : Ready (l.base x (k+1)) (prog c) (k+1) (data c v (k+1))

variable {l : Line} {x : Row} {c : Cards} {v : Values} {k : Nat}

theorem Valid.visits (g : Valid l c v) (h : Ready x (prog c) 0 (data c v 0)) (k : Nat) :
    Visit l x c v k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have a : Ready (l.base x k) (prog c) k (data c v k) := by
      cases k with
      | zero => exact h
      | succ k => exact (ih k (by omega)).next
    have r : l.pulse x k=input l c v k := by
      rw [Line.pulse,input]
      split
      next z => exact (ih _ (Line.earlier z)).tap
      rfl
    obtain ⟨b,e,t,d,q⟩ := Card.pass (y:=supply (prog c) (k+1)) (g.admit k) a.installed
    rw [←r,←l.atTurn,g.next] at d q
    rw [←r,←l.atTurn] at e t
    rw [←l.next] at q
    exact ⟨a,b,e,t,d,q⟩

theorem Valid.screen (g : Valid l c v) (h : Ready x (prog c) 0 (data c v 0)) :
    Screen (l.movie x) (fun k => data c v (k+1)) := by
  constructor
  · intro k
    rw [depart,l.within _ _ _ (by unfold period;decide)]
    exact ⟨_,(g.visits h k).departure⟩
  intro k j u
  rw [depart,Nat.add_assoc,l.within _ _ _ (by unfold period;omega),
    l.within _ _ _ (by unfold period;omega),run_add]

theorem Valid.taps (g : Valid l c v) (h : Ready x (prog c) 0 (data c v 0)) (t : Nat) :
    sparse (l.movie x) t ↔ ∃k,t=anchor k ∧ mark c v (k+1)=true := by
  rw [(g.screen h).taps]
  simp only [data,mark,Mode.marked]

end Rule30.Penta.Toll.Station
