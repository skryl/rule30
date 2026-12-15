import Rule30.HiddenTileFirVeto

/-! Changes to ordinary instruction entries are literal changes at
the corresponding physical test after the Queue execution. -/
namespace Rule30.HiddenTile.Fir
open Difference.Pivot
open Difference.Pivot.Port (Card applyAll duration origin contact)

variable {cs ds : List Card}

theorem sameHigh (a b l r u v : Bool) (len : cs.length=ds.length) :
    ∀i≥offset cs.length-4850,load a b l r cs i=load a b u v ds i := by
  intro i hi
  by_cases q : i<offset cs.length+4989
  · rw [placed _ _ _ _ _ _ q,placed _ _ _ _ _ _ (by rwa [←len]),raw,raw,attach,attach,←len,
      if_neg (by omega),if_neg (by omega)]
  rw [above _ _ _ _ _ _ (by omega),above _ _ _ _ _ _ (by rw [←len];omega),←len]

theorem relative (a b l r u v : Bool) (as : List Card) (len : cs.length=ds.length) :
    ∀i≥origin (width (as++cs).length) cs.length,
      run (load a b l r (as++cs)) (4852+duration as.length) i=
      run (load a b u v (as++ds)) (4852+duration as.length) i := by
  have e : (as++cs).length=(as++ds).length := by
    rw [List.length_append,List.length_append,len]
  have p := (initial a b l r (as++cs)).delivered
  have q := (initial a b u v (as++ds)).delivered
  rw [←e] at q
  rw [run_add,run_add]
  apply Port.preserved as p q len
  intro i hi
  by_cases g : origin (width (as++cs).length) (as++cs).length=i
  · have z := q.1
    rw [←e] at z
    rw [←g,p.1,z]
  exact Port.forward (sameHigh a b l r u v e) _ _ (by unfold offset;omega)

theorem entries (a b l r : Bool) (as : List Card) (c : Card) (cs : List Card) (u v : Bool) :
    run (load a b l r (as++c.flip u v::cs)) (4852+duration as.length)=
      Port.edit (run (load a b l r (as++c::cs)) (4852+duration as.length))
        (origin (width (as++c::cs).length) (c::cs).length) u v false := by
  have p := (stages as (c::cs) (initial a b l r _)).edit u v false
  have q := stages as (c.flip u v::cs) (initial a b l r _)
  rw [Bool.xor_false] at p
  have g := relative (cs:=c.flip u v::cs) (ds:=c::cs) a b l r l r as rfl
  have l1 : (as++c.flip u v::cs).length=(as++c::cs).length := by simp
  rw [l1] at q g
  funext i
  by_cases h : i<origin (width (as++c::cs).length) (c::cs).length
  · exact (q.2 i h).trans (p.2 i h).symm
  have e : origin (width (as++c::cs).length) (c::cs).length≤i := by omega
  rw [g _ e,Port.edit,if_neg (by omega),if_neg (by omega)]
  simp

theorem terminalHigh (a b l r u v : Bool) (cs : List Card) :
    ∀i≥-14,run (load a b l r cs) (date cs.length) i=
      run (load a b u v cs) (date cs.length) i := by
  have e := relative (cs:=[]) (ds:=[]) a b l r u v cs rfl
  have p := stages cs [] (initial a b l r _)
  have q := stages cs [] (initial a b u v _)
  rw [List.append_nil] at p q
  rw [List.append_nil,show origin (width cs.length) ([] : List Card).length=Port.port (width cs.length)
    by simp [origin]] at e
  have h := Port.State.high p q e
  rw [←run_add,←run_add,←Nat.add_assoc] at h
  exact h

theorem terminal (a b l r : Bool) (cs : List Card) (u v : Bool) :
    run (load a b (l ^^ u) (r ^^ v) cs) (date cs.length)=
      change (run (load a b l r cs) (date cs.length)) u v false := by
  have g (s t : Bool) : Difference.Pivot.Ready (run (load a b s t cs) (date cs.length)) s t := by
    rw [date,contact,run_add]
    have h := (initial a b s t cs).delivered.finish
    rw [←run_add,←Nat.add_assoc] at h
    exact h.ready
  have p := g (l ^^ u) (r ^^ v)
  have q := changed (g l r) u v false
  funext i
  by_cases west : i≤ -32
  · rw [p.1 i west,q.1 i west]
  by_cases near : i< -14
  · have z := (p.2 (i+64).toNat (by omega)).trans (q.2 (i+64).toNat (by omega)).symm
    rwa [show (-64:Int)+↑(i+64).toNat=i by omega] at z
  rw [terminalHigh _ _ _ _ l r _ i (by omega),change,if_neg (by omega),if_neg (by omega)]
  simp

end Rule30.HiddenTile.Fir
