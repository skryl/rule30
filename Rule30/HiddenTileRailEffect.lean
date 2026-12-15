import Rule30.HiddenTileRailMachine

/-! Which command candidates can change all later memory
readings? The exact criterion is independent of the duration
of storage. -/
namespace Rule30.HiddenTile.Rail
open Buffer (Command applyAll duration pass)
open Restart (Bits)

theorem Loaded.pivotal {x : Row} {b : Bool} {a : Command} {as rs : List Command}
    (p : Loaded x b (as++a::rs)) (l : a.clear=false) (m : Nat) :
    (run x (duration (as++a::rs).length+68+68*m) (1-10*↑m)=false ∧
      run (Buffer.clearAt (run x (duration as.length)) (port (a::rs)))
        (48+(duration rs.length+68+68*m)) (1-10*↑m)=true) ↔
      run x (duration as.length+782) (port (a::rs)-119)=true ∧
      ∀ c∈rs, c=pass := by
  have q := across as p
  rw [p.latch,q.causal l,Buffer.append,applyAll,Buffer.Command.next,l,
    if_neg (by decide : ¬false=true),run_add,q.ready.live.1,←Buffer.sensitive]
  simp

def extra (as rs : List Command) :=
  rs++List.replicate (padding (as.length+rs.length+1)) pass

theorem padded (as rs : List Command) (a : Command) :
    pad (as++a::rs)=as++a::extra as rs := by
  simp only [pad,extra,List.length_append,List.length_cons,List.append_assoc,List.cons_append,
    Nat.add_assoc]

theorem exposed {f : Bits → List Command} {v : Bits} {as rs : List Command} {a : Command}
    (h : f v=as++a::rs) (b : Bool) :
    Loaded (run ((machine f).row (b::v)) 48) b (as++a::extra as rs) := by
  rw [row,h,←padded]
  exact program _ _

theorem pivotal {f : Bits → List Command} {v : Bits} {as rs : List Command} {a : Command}
    (h : f v=as++a::rs) (l : a.clear=false) (b : Bool) (m : Nat) :
    let x := (machine f).row (b::v)
    let j := port (a::extra as rs)
    (run x (time (f v).length+68*m) (1-10*↑m)=false ∧
      run (Buffer.clearAt (run x (48+duration as.length)) j)
        (48+(duration (extra as rs).length+68+68*m)) (1-10*↑m)=true) ↔
      run x (48+duration as.length+782) (j-119)=true ∧ ∀ c∈rs, c=pass := by
  have p := (exposed h b).pivotal l m
  have r : (∀ c∈extra as rs, c=pass) ↔ (∀ c∈rs, c=pass) := by
    constructor
    · exact fun g c hc => g c (List.mem_append_left _ hc)
    intro g c hc
    rcases List.mem_append.mp hc with u | u
    · exact g c u
    exact (List.mem_replicate.mp u).2
  dsimp only
  rw [←run_add,←run_add,←run_add,r,←padded] at p
  rw [shape,h,amount]
  simpa only [Nat.add_assoc] using p

end Rule30.HiddenTile.Rail
