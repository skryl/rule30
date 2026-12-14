import Rule30.Crossing.SecondSpacing

/-!
All preloads, all first writes, all second writes, and the ensuing
sender packets are each visible on a common row. Three intervening
permutations suffice to choose an independent late control for every
address in addition to the two arbitrary bits present at its first write.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Switch (Pair)

theorem marked (s : Pair) (as : List Pair) (p : Pair) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board s (as++p::ps)
    let i := as.length
    let t := send s as
    Switch.bank (view x n i 0) p.1 p.2 ∧
    Mark (view x n i 15) (!p.1) (p.2 ^^ t.1) t.1 t.2 := by
  let x := board s (as++p::ps)
  have blank : ∀ j : Int, 5 < j → x j = false := (fixed_tails s _).2
  have h := prepared s as p ps
  have m := arrived (supply (a:=p.1) (b:=p.2)
    (ps:=padding as.length ++ expand (as.length+1) ps) h.1).1 h.2
  have p0 (z : Row) : preload z = dest z 0 := by
    funext i;simp [preload,dest,front,run,atSite]
  have z := h.pass.1
  rw [p0,←at_round] at z
  rw [show first (stage x (slot as.length))=view x as.length as.length 15 from
    (at_round x as.length 15).symm] at m
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [timing x blank le _ _ (by omega)]
    exact z j hj
  · intro j hj
    rw [timing x blank le _ _ (by change -46 ≤ -(46:Int)+_;omega)]
    exact m.1 j hj
  · intro j hj
    rw [timing x blank le _ _ (by omega)]
    exact m.2 j hj

theorem synchronized (s : Pair) (as : List Pair) (p : Pair) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board s (as++p::ps)
    let i := as.length
    let t := send s as
    let r := earlier t p clean
    let q := later t r clean
    Switch.bank (view x n i 0) p.1 p.2 ∧
    Switch.bank (view x n i 15) r.1 r.2 ∧
    Switch.bank (view x n i 23) q.1 q.2 ∧
    Switch.bank (atSite (view x n i 50) (-46)) (dispatch r q).1 (dispatch r q).2 := by
  obtain ⟨p0,m⟩ := marked s as p ps n le
  have w := m.next
  have y := emit m.present w
  rw [finish,second,←combine,advance] at y
  rw [second,advance] at w
  simp only [earlier,later,clean,Bool.xor_false]
  exact ⟨p0,m.packet,w,y⟩

/-- The three bits choose three permutations from the two available
generators. The other cells of these intervening pairs are all 1. -/
def steer (s : Pair) (v : Bool) : List Bool :=
  if s = (true,v) then [false,false,false]
  else if s.1 then [false,true,false]
  else if v then [true,false,false] else [false,false,true]

theorem steer_length (s : Pair) (v : Bool) : (selectors (steer s v)).length = 3 := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> cases v <;> decide

theorem steered {s : Pair} (h : Live s) (v : Bool) :
    send s (selectors (steer s v)) = (true,v) := by
  obtain ⟨a,b⟩ := s
  unfold Live at h;revert h
  cases a <;> cases b <;> cases v <;> decide

structure Cell where
  low : Bool
  high : Bool
  control : Bool

def Cell.load (p : Cell) : Pair := (!p.low,!p.high)
def source : List Cell → Pair
  | [] => (true,false)
  | p::_ => (true,p.control)
def link (p : Cell) (cs : List Cell) :=
  selectors (steer (next (true,p.control) p.load) (source cs).2)
def program : List Cell → List Pair
  | [] => []
  | p::ps => p.load :: (link p ps ++ program ps)
def array (cs : List Cell) := board (source cs) (program cs)

theorem link_work (p : Cell) (cs : List Cell) :
    send (next (true,p.control) p.load) (link p cs) = source cs := by
  rw [link,steered (live _ _)]
  cases cs <;> rfl

theorem unit (ls : List Cell) (p : Cell) (rs : List Cell) :
    ∃ as ps : List Pair,
      as.length = 4*ls.length ∧ program (ls++p::rs) = as++p.load::ps ∧
      send (source (ls++p::rs)) as = (true,p.control) := by
  induction ls with
  | nil => exact ⟨[],link p rs ++ program rs,rfl,rfl,rfl⟩
  | cons q ls ih =>
    obtain ⟨as,ps,ha,hb,hc⟩ := ih
    let l := link q (ls++p::rs)
    refine ⟨q.load::(l++as),ps,?_,?_,?_⟩
    · rw [List.length_cons,List.length_append,ha,List.length_cons]
      have z : l.length=3 := steer_length _ _
      omega
    · rw [List.cons_append,program,hb,List.cons_append,List.append_assoc]
    · rw [List.cons_append,source,send,send_append]
      exact (congrArg (fun s => send s as) (link_work q _)).trans hc

/-- Arbitrarily prescribed first packets and independent controls
on a single orbit. Each control is used in the second write. -/
theorem arbitrary (ls : List Cell) (p : Cell) (rs : List Cell)
    (n : Nat) (le : 4*ls.length ≤ n) :
    let x := array (ls++p::rs)
    let i := 4*ls.length
    let a := p.low
    let d := p.high
    let v := p.control
    let s := dispatch (a,d) (a ^^ d,d ^^ v)
    Switch.bank (view x n i 0) (!a) (!d) ∧
    Switch.bank (view x n i 15) a d ∧
    Switch.bank (view x n i 23) (a ^^ d) (d ^^ v) ∧
    Switch.bank (atSite (view x n i 50) (-46)) s.1 s.2 := by
  obtain ⟨as,ps,ha,hb,hc⟩ := unit ls p rs
  have z := synchronized (source (ls++p::rs)) as p.load ps n (by omega)
  rw [ha,←hb,hc] at z
  simpa [array,Cell.load,earlier,later,clean] using z

end Rule30.PhaseReader.Memory.Route.Waves
