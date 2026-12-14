import Rule30.QuickRemoteData

/-!
The first selected command is read with the same two fixed tokens.
A single-site diagnostic at the sender changes the operation's first
argument. A second comparison at the receiver controls the return.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay.Remote
open Return (Safe start half)

def Loaded (z : Row) (m u v : Bool) := Prefix z (panel m u v) 725
def back (z : Row) (a b : Bool) := putAt (run (out z a) 107) 35 b
def path (z : Row) (a b : Bool) (t : Nat) :=
  if t<168 then run z t
  else if t<275 then run (out z a) (t-168) else run (back z a b) (t-275)

variable {x n : Nat} {z w : Row} {m u v a b : Bool}

private theorem patch7 (x : Nat) (v : Bool) :
    putAt (state (4+107) x) 35 v=state 7 (set x 34 v) := by
  funext i
  rw [putAt,state,state,set_bit]
  by_cases p : i≤0
  · rw [if_neg (by omega),if_pos p,if_pos p];rfl
  rw [if_neg p,if_neg p]
  by_cases e : i=35
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega)]

theorem advance (r : Safe x) (b : Bool) :
    run (putAt (run (start x) 107) 35 b) 5=start (reply x b) := by
  have h := safe_edge r 107 (by decide)
  rw [drive r,edge] at h
  have f : (set (half x 107) 34 b).testBit 0=false := by rw [set_bit,if_neg (by decide),h]
  rw [drive r,patch7,run,run,run,run,run,run,one _ _ (fun _ => f),
    one _ _ (by intro p;omega),one _ _ (by intro p;omega),one _ _ (by intro p;omega),one _ _ (by intro p;omega)]
  rfl

theorem Loaded.outbound (h : Loaded z m u v) (a : Bool) :
    Prefix (out z a) (field m u v a) 557 :=
  Prefix.change h (enter m u v).1 (by decide) 54 (by decide : 168≤725) (by decide) a

theorem Loaded.inbound (h : Loaded z m u v) (a b : Bool) :
    Prefix (run (back z a b) 5) (answer m u v a b) 445 := by
  obtain ⟨x,e,q⟩ := h.outbound a
  rw [e] at q
  have r := (relay m u v a).1
  have f := q.safe (by decide) r
  have p := ((q.flow (by decide : 107+450≤557)).change 35 b).flow (by decide : 5+445≤450)
  rw [advance f,advance r] at p
  rw [back,e,advance f]
  exact ⟨_,rfl,p⟩

theorem Loaded.send (h : Loaded z m u v) : run z 168 55=v := by
  rw [Prefix.same h |>.flow (by decide : 168+55≤725) 55 (by decide),
    boundary (enter m u v).1 (by decide)]
  exact (enter m u v).2.2.1

theorem Loaded.receive (h : Loaded z m u v) (a : Bool) :
    run (out z a) 107 35=op m u a := by
  rw [(h.outbound a).same.flow (by decide : 107+35≤557) 35 (by decide),
    drive (relay m u v a).1]
  exact (relay m u v a).2.2.1

theorem Loaded.stencil (h : Loaded z m u v) (a : Bool) :
    let y := run (out z a) 106
    y 36=y 34 ∧ y 35=(y 34^^op m u a) ∧ (op m u a=true → y 34=false) := by
  have f := (h.outbound a).same.flow (by decide : 106+36≤557)
  dsimp only
  rw [f 36 (by decide),f 34 (by decide),f 35 (by decide),drive (relay m u v a).1]
  exact (relay m u v a).2.2.2.1

theorem Loaded.ordinary (h : Loaded z m u v) : First z (due m u v v) (op m u v) :=
  Prefix.hit h (by unfold due;have := bounds m u v v (op m u v);omega)
    (enter m u v).1 (enter m u v).2.1

theorem Loaded.changed (h : Loaded z m u v) (a : Bool) :
    First (out z a) (due m u v a-168) (op m u a) :=
  (h.outbound a).hit (by unfold due;have := bounds m u v a (op m u a);omega)
    (relay m u v a).1 (relay m u v a).2.1

theorem Loaded.relayed (h : Loaded z m u v) (a b : Bool) :
    First (run (back z a b) 5) (when m u v a b-280) b :=
  (h.inbound a b).hit (by have := bounds m u v a b;omega)
    (check m u v a b).1 (check m u v a b).2

theorem Loaded.first (h : Loaded z m u v) (a b : Bool) :
    (token b).fires (path z a b (when m u v a b)) ∧
    ∀ i, i<when m u v a b → ∀ c, ¬(token c).fires (path z a b i) := by
  have l := bounds m u v a b
  constructor
  · rw [path,if_neg (by omega),if_neg (by omega),
      show when m u v a b-275=5+(when m u v a b-280) by omega,run_add]
    exact (h.relayed a b).token
  intro i hi c
  rw [path]
  split
  · exact h.ordinary.earlier i (by unfold due;have := bounds m u v v (op m u v);omega) c
  split
  · exact (h.changed a).earlier _ (by unfold due;have := bounds m u v a (op m u a);omega) c
  by_cases u0 : i<280
  · intro p
    have y : Same (back z a b) (run (out z a) 107) 34 :=
      fun j hj => if_neg (by omega)
    apply (h.changed a).earlier (107+(i-275))
      (by unfold due;have := bounds m u v a (op m u a);omega) c
    rw [run_add]
    intro j
    have r := j.isLt
    change j.val<15 at r
    have o := y.flow (by omega : i-275+8≤34) ((token c).start+↑j.val)
      (by change -6+↑j.val≤(8:Int);omega)
    rw [←o]
    exact p j
  rw [show i-275=5+(i-280) by omega,run_add]
  exact (h.relayed a b).earlier _ (by omega) c

theorem Loaded.unedited (h : Loaded z m u v) : out z v=run z 168 := by
  rw [out,←h.send,putAt_same]

theorem Loaded.storage (h : Loaded z m u v) : run z 275 35=op m u v := by
  have p := h.receive v
  rwa [h.unedited,←run_add] at p

theorem Loaded.natural (h : Loaded z m u v) (t : Nat) :
    path z v (op m u v) t=run z t := by
  have p : back z v (op m u v)=run z 275 := by
    rw [back,h.unedited,←run_add,←h.storage]
    exact putAt_same _ _
  rw [path]
  split
  · rfl
  split
  · rw [h.unedited,←run_add,show 168+(t-168)=t by omega]
  rw [p,←run_add,show 275+(t-275)=t by omega]

end Rule30.Quick.Dispatch.Feed.Relay.Remote
