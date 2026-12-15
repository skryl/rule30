import Rule30.DoubleRelayDigitView

/-!
Two adjacent literal cells suffice to read the active label.
The last pair moves the actual odd exit into the high cell,
keeps it across a full idle slot and uses the result to route
the next label. A high-cell edit is valid for either label with
first component true. The unread arithmetic commands stay fixed.
-/
namespace Rule30.Two.RelayDigit
open Feedback
open Feedback.Five (Device)
open Recurrent

def probe (z : Row) (c : Int) : Label := (!z (c+6),z (c+7))

variable {p : Table} {j : Job} {q : Label} {d k : Nat} {x y z : Row} {b c : Bool}

private theorem lower (q : Label) : (!(Five.packet (index q)).testBit 6)=q.1 := by
  rcases q with ⟨g,c⟩;cases g <;> cases c <;> rfl

theorem cells (v : Five.Held (frame x k) y (index q)) (j : Job) (d : Nat) :
    probe (run (board j d x) (13*k)) (center j d-6*k)=q := by
  have r (i : Nat) (h : i<8) :
      run (board j d x) (13*k) (center j d-6*k+i)=(Five.packet (index q)).testBit i := by
    unfold board Wall.place
    rw [translate,v.data i h,frame]
    congr 1;unfold center;omega
  have a := r 6 (by decide)
  have b := r 7 (by decide)
  rw [show (↑(6:Nat):Int)=6 from rfl] at a
  rw [show (↑(7:Nat):Int)=7 from rfl] at b
  rw [probe,a,b,lower,wire]

theorem Ready.observe (a : Ready p j q d x) : probe (board j d x) (center j d)=q := by
  have h : Five.Held (frame x 0) ((train p j).strip d) (index q) := by rw [frame_zero];exact a.live
  simpa [run] using cells h j d

theorem Ready.idle (a : Ready p j q d x) (l : j.done=false) (u : j.turn=none) :
    probe (run (board j d x) 130) (center j d-60)=q := by
  have v := a.next l
  rw [Job.apply,u,command,u,RelayDigit.idle,Device.cost_map] at v
  exact cells v.live j d

def remaining (p : Table) (j : Job) (d : Nat) :=
  Control.Dense.load (train p j.next).tape (endTape d)

def choose (p : Table) (b : Bool) := idle.seq (Device.map (dispatch p b))

theorem Ready.choice (a : Ready p j q d x) (l : j.done=false) (u : j.turn=some b) :
    (choose p b).Live (frame x 10) (remaining p j d) (index (twist b q)) := by
  have v := a.live
  rw [train,dif_neg (by rw [l];decide)] at v
  have h := v.split.1
  rw [command,u] at h
  have i : (select p b).Live x _ (index q) := h
  have s := i.split.2
  rw [Device.cost_map,Device.apply_map,showExit,identify] at s
  exact s

theorem Ready.decision (a : Ready p j q d x) (l : j.done=false) (u : j.turn=some b) :
    probe (run (board j d x) 130) (center j d-60)=twist b q ∧
    probe (run (board j d x) 260) (center j d-120)=twist b q := by
  have v := a.choice l u
  have h := v.split.2
  rw [RelayDigit.idle,Device.cost_map,Device.apply_map,id_eq,← frame_add] at h
  exact ⟨cells v j d,cells h j d⟩

theorem Ready.final (a : Ready p j q d x) (l : j.done=true) :
    run (board j d x) 130 (center j d-60+7)=(!p.accept q) := by
  have v := a.live
  rw [train,dif_pos l] at v
  have h := (Device.map (result p)).run v
  change Five.Held (frame x (Device.map (result p)).cost) _ _ at h
  rw [Device.cost_map,Device.apply_map,result,identify] at h
  cases r : p.accept q
  · rw [r,if_neg (by decide),← show index (false,true)=1 from rfl] at h
    have l := congrArg (fun v : Label => v.2) (cells h j d)
    simpa only [probe,show 13*10=130 from rfl,show (6:Int)*↑(10:Nat)=60 from rfl] using l
  rw [r,if_pos rfl,← show index (false,false)=0 from rfl] at h
  have l := congrArg (fun v : Label => v.2) (cells h j d)
  simpa only [probe,show 13*10=130 from rfl,show (6:Int)*↑(10:Nat)=60 from rfl] using l

theorem invert {r : Row} (h : Five.Held r y (index (true,c))) :
    Five.Held (toggle r 7) y (index (true,!c)) := by
  refine ⟨?_,?_⟩
  · intro i hi;rw [toggle,if_neg (by omega)];exact h.base _ hi
  have z := changed h.data 7
  rw [show Five.packet (index (true,c)) ^^^ (1 <<< 7)=Five.packet (index (true,!c))
    by cases c <;> rfl] at z
  exact z

theorem Ready.flip (a : Ready p j (true,c) d x) : Ready p j (true,!c) d (toggle x 7) :=
  ⟨invert a.live,a.clear⟩

theorem flip_site (j : Job) (d : Nat) (x : Row) (i : Int) :
    board j d (toggle x 7) i≠board j d x i ↔ i=center j d+7 := by
  unfold board Wall.place center
  rw [toggle_one];omega

theorem flip_board (j : Job) (d : Nat) (x : Row) :
    toggle (board j d x) (center j d+7)=board j d (toggle x 7) := by
  funext i
  simp only [toggle,board,Wall.place,center]
  split <;> split <;> first | rfl | omega

end Rule30.Two.RelayDigit
