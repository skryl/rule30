import Rule30.CompassQueueFlareFocusOrigin

/-! A selected command on any cyclic table, encoded with fixed
exteriors and a literal raw header. The selector specifies how many
initial symbols to process. Out-of-range or wrong-phase requests
receive one fixed silent installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Any
open Pulse (Word)
open Fast (raw shape)
open Plan (Target)
open CTS (next initial)
open Prefix (alarm)

variable (d : Target) (f : Word → Nat) (w : Word)

def seed := rawOrigin (raw d.prog)
def ordinary := Focus.code (seed d) d.prog (↑(raw d.prog).length+2) f

def allowed := f w≤w.length ∧ Queue.phase d.prog (3*f w)=d.mark
instance : Decidable (allowed d f w) := by unfold allowed;infer_instance

def chosen := if allowed d f w then w else []

private def route (q : Encoding) (g : Word → Word) : Encoding where
  left := q.left
  right := q.right
  start v := q.start (g v)
  data v := q.data (g v)

private theorem routed (q : Encoding) (g : Word → Word) (v : Word) :
    (route q g).row v=q.row (g v) := rfl

def code := route (ordinary d f) (chosen d f)

theorem installed :
    (code d f).row w=
      test (seed d) d.prog ((chosen d f w).take (f (chosen d f w)))
        ((chosen d f w).drop (f (chosen d f w))) :=
  by
    rw [code,routed,ordinary]
    exact encoded (seed d) d.prog _ (room (raw d.prog)) f (chosen d f w)

theorem denied (h : ¬allowed d f w) : ¬rings ((code d f).row w) := by
  rw [installed,chosen,if_neg h]
  simp [verdict,batch]

theorem selected (h : allowed d f w) :
    (code d f).row w=test (seed d) d.prog (w.take (f w)) (w.drop (f w)) := by
  rw [installed,chosen,if_pos h]

theorem response :
    alarm.eventually ((code d f).row w) ↔
      f w≤w.length ∧ d.marked (iterateSource next (initial d.prog w) (f w)) := by
  rw [Prefix.hears]
  have a (l : f w≤w.length) :
      iterateSource next (initial d.prog w) (f w)=
      cfg d.prog (3*f w) (w.drop (f w)++batch d.prog 0 (w.take (f w))) := by
    have z := complete d.prog (w.take (f w)) (w.drop (f w))
    rw [List.take_append_drop,address,List.length_take,Nat.min_eq_left l] at z
    exact z
  constructor
  · intro g
    have h : allowed d f w := Classical.byContradiction (fun v => denied d f w v g)
    rw [selected d f w h,verdict] at g
    rw [a h.1]
    exact ⟨h.1,h.2,g⟩
  rintro ⟨l,v⟩
  rw [a l] at v
  rw [selected d f w ⟨l,v.1⟩,verdict]
  exact v.2

theorem safe (g : ¬Halts next d.marked (initial d.prog w)) :
    ¬alarm.eventually ((code d f).row w) :=
  fun e => g ⟨f w,((response d f w).mp e).2⟩

theorem empty : ¬alarm.eventually ((code d f).row []) := by
  rw [response]
  exact fun v => Queue.silent (p:=d) (c:=initial d.prog []) rfl _ v.2

theorem scheduled (u v : Word) (l : f (u++v)=u.length)
    (g : Queue.phase d.prog (address u)=d.mark) :
    (code d f).row (u++v)=test (seed d) d.prog u v := by
  have h : allowed d f (u++v) := by
    rw [allowed,l,List.length_append]
    exact ⟨by omega,g⟩
  rw [selected _ _ _ h,l,List.take_left,List.drop_left]

theorem promoted (u v : Word) (l : f (u++v)=u.length)
    (g : Queue.phase d.prog (address u)=d.mark) :
    let c := reader d.prog u v (power (raw d.prog))
    let x := (code d f).row (u++v)
    let n := duration d.prog u v.length
    let j := address u
    let s := iterateSource next (initial d.prog (u++v)) u.length
    c.x=x ∧ c.Loaded d.prog ∧ c.State s n ∧ c.parse (c.row n) j s.tape=true ∧
    c.tap (j+1)+↑(c.P*n:Nat)=pin (seed d) d.prog u v.length ∧
    (rings x ↔ c.Mark d.prog.size d.mark.val (c.row n)) := by
  dsimp only
  rw [scheduled d f u v l g]
  exact ⟨rfl,configured _ _ _ _ (literal _),atHead u v _ g⟩

theorem preceding (u v : Word) (l : f (u++v)=u.length)
    (g : Queue.phase d.prog (address u)=d.mark) (i : Nat) (h : i<u.length) :
    let c := reader d.prog u v (power (raw d.prog))
    let x := (code d f).row (u++v)
    let s := iterateSource next (initial d.prog (u++v)) i
    ∃ n<duration d.prog u v.length,c.State s n ∧ c.parse (c.row n) (3*i) s.tape=true ∧
      (¬alarm.fires (run x (c.P*n)) ∧ ¬Key.event (run x (c.P*n))) ∧
      ∃ t,0<t ∧ n+t≤duration d.prog u v.length ∧
        (∀ r,c.RawMove (shape d.prog) (c.row n) r ↔ r=t) ∧ c.State (next s) (n+t) := by
  dsimp only
  rw [scheduled d f u v l g]
  exact follows d.prog u v (power _) (literal _) i h

theorem exchange (u v : Word) (l : ∀ b,f (u++b::v)=u.length)
    (g : Queue.phase d.prog (address u)=d.mark) :
    let t := tick (seed d) d.prog u (v.length+1)
    let a := pin (seed d) d.prog u (v.length+1)
    Copy.flip (run ((code d f).row (u++false::v)) t) a=
      run ((code d f).row (u++true::v)) t := by
  dsimp only
  rw [scheduled d f _ _ (l false) g,scheduled d f _ _ (l true) g]
  exact single ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Any
