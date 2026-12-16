import Rule30.DoubleRelayKillPinRingRead
import Rule30.DoubleRelayKillPinMixedEdit

/-!
At each live boundary the two physical singleton writes control
a command. The newly written bit is read by the next device.
The interface tolerates arbitrary replacement of all cells
east of its guard, including every later copy of the decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
open Two.Feedback Control Rule30.Packet Routing.Op
set_option Elab.async false

def test (s : Supply) (d : Bool) (h : Test) (k : Nat) :=
  inspect d h (wire (old s k) (resume s.later+3+5))
def stage (s : Supply) (d : Bool) (h : Test) (k : Nat) :=
  Job.adjust (test s d h k) d act
def rest (s : Supply) (d : Bool) (h : Test) (k : Nat) :=
  Job.tape (schedule s d h) (finished s k+1)
def pin (s : Supply) (x : Row) (k : Nat) := run x (spot (finished s k))
def command (s : Supply) (x : Row) (k : Nat) := run x (write (finished s k))

variable {d : Bool} {h : Test} {z y w : Bits} {k : Nat} {x r : Row}

theorem closing (s : Supply) (d : Bool) (h : Test) (k : Nat) :
    schedule s d h (finished s k)=Job.rewrite (test s d h k) d act := by
  have l : resume s.later+3+5<turns s.later := by unfold turns resume;omega
  rw [←together,final,marker,schedule,(clock _ _ _ l).1,(clock _ _ _ l).2,job,
    if_pos (by rw [count];unfold turns resume;omega)]
  rfl

theorem chosen (s : Supply) (e : Renew.spin (tag d h) z k=some y) :
    test s d h k (state s d h z (finished s k))=h y := by
  have l : resume s.later+3+5<turns s.later := by unfold turns resume;omega
  rw [state,←together,Nat.add_sub_cancel,final,marker,atTime _ _ _ _ _ l,e,test,inspect,inverse]
  rfl

theorem available (s : Supply) (e : Renew.spin (tag d h) z k=some y)
    (a : Job.Ready (schedule s d h) (finished s k) x (state s d h z (finished s k))) :
    let p := stage s d h k
    Spur.Ready (run x 659) (Spur.sync (p.far (rest s d h k))) ∧ run x 659 (-303)=h y := by
  have l := a.prepared
  rw [closing] at l
  obtain ⟨g,v⟩ := Meet.ready (p:=stage s d h k) l a.2
  exact ⟨g,v.trans (chosen s e)⟩

theorem contact (s : Supply) (e : Renew.spin (tag d h) z k=some y) :
    let p := stage s d h k
    let r := pin s (row s d h z) k
    Spur.Ready r (Spur.sync (p.far (rest s d h k))) ∧ r (-303)=h y := by
  have u := available s e (ready s d h z (finished s k))
  dsimp only at u
  rwa [←run_add] at u

theorem word (s : Supply) (e : Renew.spin (tag d h) z k=some y) :
    (stage s d h k).second.Trace (command s (row s d h z) k) (rest s d h k) (choice d h y) := by
  obtain ⟨a,g⟩ := contact s e
  have t := Meet.transmit a
  rw [g,pin,←run_add,show spot (finished s k)+(21+(stage s d h k).gap)=write (finished s k) by
    rw [show (stage s d h k).gap=9 by rfl];unfold spot write;omega] at t
  exact t

theorem coded (s : Supply) {b : Bool}
    (a : (stage s d h k).second.Trace r (rest s d h k) b) :
    Has r (-339) 19 (Rewrite.code b) ∧
      Has (run r 65) (-350) 8 (Five.packet (Rewrite.packet b)) ∧
      Job.Packet (run r 195) (rest s d h k) (act b) := by
  have u := Rewrite.safe b
  rw [Rewrite.codes,List.all_cons,Bool.and_eq_true] at u
  have f : Has (shift (Rewrite.offset r 318) (-2)) (-19) 19 (Rewrite.code b) :=
    (readied (Dense.shielded u.1) (y:=Dense.load [295808,140453,140453,140453]
      ((stage s d h k).second.tail (rest s d h k))) a.tape).1
  refine ⟨?_,?_,Job.arrive (h:=test s d h k) (d:=d) (g:=act) a⟩
  · intro i hi
    rw [f i hi,shift,Rewrite.offset]
    congr 1;omega
  intro i hi
  have v := a.issued.data i hi
  rw [Rewrite.Pass.launch,Five.Guarded.after,shift,Ruler.frame,
    show Rewrite.offset r (stage s d h k).second.distance=(fun j => r (j-318)) by rfl,
    Recurrent.translate] at v
  rw [v]
  congr 1;omega

theorem computed (s : Supply) (e : Renew.spin (tag d h) z k=some y) :
    let x := row s d h z
    let v := writes s x k
    let a := pin s x k
    let c := command s x k
    v=y ∧ a (-303)=h v ∧ a (-302)=true ∧
      run a 20 (-331)=d ∧ run a 20 (-311)=h v ∧
      c (-321)=(d ^^ h v) ∧ Has c (-339) 19 (Rewrite.code (d ^^ h v)) ∧
      Has (run c 65) (-350) 8 (Five.packet (Rewrite.packet (d ^^ h v))) ∧
      Job.Packet (run c 195) (rest s d h k) (act (d ^^ h v)) := by
  dsimp only
  rw [generated s e]
  obtain ⟨a,b⟩ := contact s e
  have t := Meet.converge a 0 (Nat.zero_le _)
  rw [show (stage s d h k).gap=9 by rfl] at t
  have u := (word s e).pin
  rw [Rewrite.Pass.site,show (stage s d h k).second.distance=318 by rfl,show (-3:Int)-↑(318:Nat)= -321 by decide] at u
  refine ⟨rfl,b,a.2,t.1,?_,u,coded s (word s e)⟩
  exact t.2.1.trans b

/-- Replacing the contact and the entire strict east of the guard
does not require a single bit of the western tape to be changed. -/
theorem isolated (s : Supply) (e : Renew.spin (tag d h) z k=some y)
    (l : ∀ j< -303, r j=pin s (row s d h z) k j) (u : r (-302)=true) :
    (stage s d h k).second.Trace (run r 30) (rest s d h k) (d ^^ r (-303)) :=
  Meet.transmit ((contact s e).1.other l u)

theorem altered (s : Supply) (e : Renew.spin (tag d h) z k=some y) :
    let x := row s d h z
    let p := stage s d h k
    let c := command s x k
    let v := !(choice d h y)
    p.second.Trace (run (toggle (pin s x k)) 30) (rest s d h k) v ∧
    p.second.Trace (Recurrent.toggle c (-321)) (rest s d h k) v := by
  obtain ⟨a,b⟩ := contact s e
  have t := Meet.transmit a.changed
  rw [show toggle (pin s (row s d h z) k) (-303)=(!h y) by rw [toggle,Recurrent.toggle,if_pos rfl,b],
    show (stage s d h k).digit=d by rfl,show (d ^^ (!h y))=(!(choice d h y)) by
      unfold choice;cases d <;> cases h y <;> decide] at t
  have w := ready s d h z (finished s k)
  have l := w.prepared
  rw [closing] at l
  have p := Meet.changed (p:=stage s d h k) l w.2
  rw [Meet.change,←run_add,show (stage s d h k).test _=h y from chosen s e] at p
  exact ⟨t,p⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
