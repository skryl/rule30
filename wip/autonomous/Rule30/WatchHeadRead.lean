import Rule30.WatchHeadSensor

/-!
The raw hidden cell reappears at the end of the rightward search.
It supplies the high register and the selected table rewrites that
register before the new hidden value is installed.
-/
namespace Rule30.Watched.Control.Motion.Head.Hidden

open FeedRail Vault Vault.Ray
set_option maxRecDepth 8000

def Visible (z : Row) (b : Bool) :=
  (∀ i : Nat,i<50 → z (1+↑i)=word.testBit i) ∧ Stored z false ∧ z 51=b

def Loaded (z : Row) (b : Bool) := z 4=true ∧ z 36=(!b)

def Record (z : Row) (f : Gate) (b : Bool) :=
  let v := frame z 214 63
  let w := frame v (Duet.duration [gate f]) (Duet.travel [gate f])
  let y := frame z (block f).steps (block f).span
  Visible z b ∧ run z 34 35=z 51 ∧ Loaded v (run z 34 35) ∧
  Loaded w (f (!v 36)) ∧ Visible y (!w 36)

theorem visible {x : Nat} {b : Bool} (h : Live x b) (p : Rail) :
    Visible (build p x) b := by
  obtain ⟨m,e,_⟩ := known h
  have g (i : Nat) (hi : i<50) : build p x (1+↑i)=word.testBit i := by
    rw [Control.right]
    exact Match.same m _ hi
  exact ⟨g,⟨g 3 (by decide),g 35 (by decide),g 46 (by decide)⟩,e⟩

theorem loaded {x : Nat} {b : Bool} (h : Duet.Holds x (position b)) (p : Rail) :
    Loaded (build p x) b := by
  obtain ⟨u,v⟩ := Duet.entry h p
  rw [Loaded,u,v]
  cases b <;> decide

private theorem trace {x : Nat} {b : Bool} (h : Live x b) (p : Rail) :
    run (build p x) 34 35=b := by
  have z := congrArg Prod.fst ((known h).2.2.2)
  have k := Ray.above p x 34 0
  exact k.trans z

private theorem at_load {x : Nat} {b : Bool} (h : Live x b) (p : Rail) :
    frame (build (wire template 34 (compile (loader 6) p)) x) 214 63=
      build p (result (loader 6) (walk x 34)) := by
  obtain ⟨a,_⟩ := Ray.loaded (walk x 34)
  have u := depart a p
  rw [source,Ray.loader_size.1,Ray.loader_size.2,←Ray.across x 34 (compile (loader 6) p),
      Ray.common (known h).2.2.1] at u
  funext i
  have g := congrFun u i
  let z := build (wire template 34 (compile (loader 6) p)) x
  have c : shift 34 (Diagonal.Packets.Ground.right z 34)=run z 34 := by
    funext j;rw [shift,Diagonal.Packets.Ground.right,show j-↑(34:Nat)+↑(34:Nat)=j by omega]
  rw [frame,show (214:Nat)=34+180 by decide,run_add]
  change shift 63 (run (run z 34) 180) i=_
  rw [←c,moved,←shifts]
  exact g

theorem at_program {x : Nat} {b : Bool} (h : Live x b) (p : Rail) (m : Program) :
    frame (build (wire template 34 (compile (loader 6++m) p)) x) 214 63=
      source m p (result (loader 6) (walk x 34)) := by
  have e := at_load h (compile m p)
  rw [(join _ _ _ x).2.2.1]
  exact e

theorem record {x : Nat} {b : Bool} (h : Live x b) (f : Gate) (p : Rail) :
    Record (build ((block f).route p) x) f b := by
  let z := build ((block f).route p) x
  have ll : Duet.Holds (result (loader 6) (walk x 34)) (position b) := by
    have a := (known h).2.2.2
    have k := (Ray.loaded (walk x 34)).2
    rw [show (walk x 34).testBit 0=b from congrArg Prod.fst a] at k
    exact k
  have first : frame z 214 63=
      source (Duet.text [gate f]++hide) p (result (loader 6) (walk x 34)) := by
    have e : (block f).route p=wire template 34 (compile (loader 6++(Duet.text [gate f]++hide)) p) := by
      change wire template 34 (compile (body f) p)=_
      unfold body unit
      rw [List.append_assoc]
      have k : catchBit 34 false=loader 6 := by rfl
      rw [k]
    unfold z
    rw [e]
    exact at_program h _ _
  obtain ⟨a,u⟩ := Duet.run_ok ll [gate f]
  rw [transformed] at u
  have v : Loaded (frame z 214 63) b := by rw [first];exact loaded ll _
  have w : Loaded (frame (frame z 214 63) (Duet.duration [gate f]) (Duet.travel [gate f])) (f b) := by
    rw [first,Duet.duration,Duet.travel,through a]
    exact loaded u _
  have k := cycle h f
  have j : Visible (frame z (block f).steps (block f).span) (f b) := by
    unfold z
    rw [(block f).done k.1]
    exact visible k.2 _
  have t : Visible z b := visible h _
  have r : run z 34 35=b := trace h _
  change Record z f b
  dsimp only [Record]
  rw [r,t.2.2,w.2,v.2,Bool.not_not,Bool.not_not]
  exact ⟨t,rfl,v,w,j⟩

end Rule30.Watched.Control.Motion.Head.Hidden
