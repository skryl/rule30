import Rule30.Crossing.RewriteSpacing

/-!
Synchronized snapshots on the same rays. An arbitrary original
list of preloads appears 8 ticks before the first write. Every
binary list of first writes is attainable. Each such whole list is
used in place as the list of operands for the second update.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Switch (Pair)

theorem local_mark {x : Row} {v a b : Bool} {ps : List Pair}
    (h : Ready x v ((a,b)::ps)) :
    Mark (dest x 35) a (b ^^ v) (suffix b (b ^^ v)) := by
  have g := post (supply (a:=a) (b:=b) (ps:=ps) h.1).1 h.2 clean
  rw [none,first,←combine,show received v clean=v by simp [received,Switch.payload,clean]] at g
  exact g

theorem marked (v : Bool) (as : List Pair) (a b : Bool) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board v (as++(a,b)::ps)
    let i := as.length
    let d := b ^^ send v as
    Switch.bank (view x n i 27) a b ∧ Mark (view x n i 35) a d (suffix b d) := by
  let x := board v (as++(a,b)::ps)
  have blank : ∀ j : Int, 5 < j → x j = false := (fixed_tails v _).2
  have h := prepared v as (a,b) ps
  have m := local_mark h
  have z := h.pass.1
  rw [←at_round] at m z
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

theorem launch_at {y : Row} {a d k : Bool} (h : Mark y a d k) :
    Switch.bank (atSite (front y 35) (-46)) false (nand (a ^^ d) d) := by
  have z := finish_gate h.present h.next
  rw [finish,second,←combine] at z
  exact z

theorem synchronized (v : Bool) (as : List Pair) (a b : Bool) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board v (as++(a,b)::ps)
    let i := as.length
    let d := b ^^ send v as
    let c := a ^^ d
    Switch.bank (view x n i 27) a b ∧ Switch.bank (view x n i 35) a d ∧
    Switch.bank (view x n i 43) c d ∧
    Switch.bank (atSite (view x n i 70) (-46)) false (nand c d) := by
  obtain ⟨p,q⟩ := marked v as a b ps n le
  have z := q.next
  have y := launch_at q
  rw [second,advance] at z
  rw [advance] at y
  exact ⟨p,q.packet,z,y⟩

/-- Choose the sequence of prior preloads for any prescribed first
snapshot. The required initial sender v may be specified freely too. -/
def encode (v : Bool) : List Pair → List Pair
  | [] => []
  | (a,d)::ts => (a,d ^^ v) :: encode (nand (a ^^ d) d) ts

theorem enc_length (v : Bool) (ts : List Pair) : (encode v ts).length = ts.length := by
  induction ts generalizing v with
  | nil => rfl
  | cons p ts ih => obtain ⟨a,d⟩ := p;rw [encode,List.length_cons,List.length_cons,ih]

theorem enc_append (v : Bool) (us ts : List Pair) :
    encode v (us++ts) = encode v us ++ encode (send v (encode v us)) ts := by
  induction us generalizing v with
  | nil => rfl
  | cons p us ih =>
    obtain ⟨a,d⟩ := p
    rw [List.cons_append,encode,encode,List.cons_append,send,
      show next v (a,d ^^ v) = nand (a ^^ d) d by simp [next],ih]

theorem arbitrary (v : Bool) (as : List Pair) (a d : Bool) (ps : List Pair)
    (n : Nat) (le : as.length ≤ n) :
    let x := board v (encode v (as++(a,d)::ps))
    let i := as.length
    Switch.bank (view x n i 35) a d ∧ Switch.bank (view x n i 43) (a ^^ d) d ∧
    Switch.bank (atSite (view x n i 70) (-46)) false (nand (a ^^ d) d) := by
  rw [enc_append]
  let b := d ^^ send v (encode v as)
  have h := (synchronized v (encode v as) a b (encode (nand (a ^^ d) d) ps) n
    (by rw [enc_length];exact le)).2
  rw [enc_length,show (b ^^ send v (encode v as))=d by simp [b]] at h
  exact h

end Rule30.PhaseReader.Memory.Route.Double
