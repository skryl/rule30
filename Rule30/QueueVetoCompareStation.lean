import Rule30.QueueVetoCompareTime

/-! Fixed exteriors, one site pair and one-site recurrence.
The observer does not consult either the data or the schedule. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open CopperGuard.Two (hitAt)
open Repetition (Failed)
open Watched (alarm)

def links := b.trigger+1
def shift := b.station-41*↑b.links
def row := Copper.place b.line b.shift
def cells := (↑socket.width+b.crown-b.shift+327).toNat
def due := b.trigger+(72+129*b.links)

def encode (f : Word → Board) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := -327
  data w := List.ofFn fun i : Fin (f w).cells => (f w).row (-327+↑i.val)

theorem left : Lower b.row (-328) 0 := by
  have g := (Coupler.downstream (Copper.rewound b.response.1.1) 9).phase
    (u:=0) (by decide)
  intro i
  rw [row,Copper.place,show b.shift+(-328-↑i)=
    b.station-41*↑b.trigger-41*↑(9:Nat)-↑i by unfold shift links;omega,g]

theorem right (i : Int) (l : -327+↑b.cells≤i) : b.row i=false := by
  unfold cells at l
  rw [row,Copper.place,b.header _ (by omega),top,socket.north _ (by omega)]

theorem encoded (f : Word → Board) (w : Word) : (encode f).row w=(f w).row := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  by_cases h : i< -327
  · rw [if_pos h,wall_read]
    have e := (f w).left (-327-i-1).toNat
    rw [show -328-↑(-327-i-1).toNat=i by omega] at e
    exact e.symm
  rw [if_neg h]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show -327+↑(i- -327).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn] at g
  rw [(f w).right i (by omega)]
  simp [Period.read]

def point (t : Nat) (i : Int) := i+↑t-b.shift

theorem physical (t : Nat) (i : Int) :
    run b.row t (b.point t i)=frame b.line t i := by
  rw [row,Copper.translate,point,show b.shift+(i+↑t-b.shift)=i+↑t by omega]
  rfl

theorem moving (w : Word) (j : Nat) (i : Int) :
    run b.row (commandAt w j) (b.point (commandAt w j) i)=
      (b.clock w).row (stamp w j) i := by rw [physical,projection]

theorem report (q : b.good=true) : Watched.Control.First b.row b.due := by
  obtain ⟨g,e⟩ := b.response
  rw [bad,q,Bool.not_true] at e
  have h := (Copper.announce g (Copper.clean g.1 (Nat.lt_succ_self _)) e).1
  exact ⟨(hitAt ..).mpr h.1,fun t l a => h.2 t l ((hitAt ..).mp a)⟩

theorem never (q : b.good=false) (t : Nat) : ¬alarm.fires (run b.row t) := by
  rw [row,hitAt]
  obtain ⟨g,e⟩ := b.response
  rw [bad,q,Bool.not_false] at e
  by_cases l : t<b.trigger
  · obtain ⟨_,_,_,p⟩ := Copper.clean g.1 (n:=b.links) (Nat.lt_succ_self _)
    exact p t l
  rw [show t=b.trigger+(t-b.trigger) by omega,run_add]
  exact (g.block e).1 _ _

theorem decision : alarm.eventually b.row ↔ b.good=true := by
  cases q : b.good
  · exact iff_of_false (fun ⟨t,h⟩ => b.never q t h) (by decide)
  exact iff_of_true ⟨_,(b.report q).1⟩ rfl

theorem heartbeat : Failed (run b.row) 0 ↔ b.good=true := by
  obtain ⟨g,e⟩ := b.response
  rw [row,Copper.centered,shift,
    Copper.inTime g (Copper.clean g.1 (n:=b.links) (Nat.lt_succ_self _)),e,bad]
  simp

theorem noPremature (t : Nat) (l : t<b.due) : ¬alarm.fires (run b.row t) := by
  cases q : b.good
  · exact b.never q t
  exact (b.report q).2 t l

end Board
end Rule30.QueueVeto.Compare
