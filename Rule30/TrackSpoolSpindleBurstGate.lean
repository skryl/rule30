import Rule30.TrackSpoolSpindleBurst

/-!
Proof of one header or payload operation against an arbitrary east.
The three stages consume previously generated data at the same
velocity, with no intervening changes to the orbit.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter printed)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxHeartbeats 3500000

variable {x : Row} {j : Int} {a c : Symbol} {keep : Bool} {ps : List Part}

theorem label : ∀i h : Fin 3,∀k : Bool,
    let u := pick i
    let v := pick h
    let y := first u v
    let z := second u v k
    (if y.testBit 8 ^^ y.testBit 9
      then List.ofFn (fun f : Fin 8 => y.testBit (4+(7-f.val))) else [])=
      printed chunk (emit u v) ∧
    (if z.testBit 6 ^^ z.testBit 7
      then List.ofFn (fun f : Fin 8 => z.testBit (7-f.val)) else [])=
      printed input (accept (emit u v) k) := by
  decide +kernel

theorem Y.read (h : Y x j c a) : readY x j=printed chunk (emit c a) := by
  obtain ⟨u,rfl⟩ := picked c
  obtain ⟨v,rfl⟩ := picked a
  let d := first (pick u) (pick v)
  have p : paper x (j+4) 8=List.ofFn (fun i : Fin 8 => d.testBit (4+(7-i.val))) := by
    unfold paper
    congr 1
    funext i
    rw [show j+4+↑(8-1-i.val:Nat)=j+↑(4+(7-i.val):Nat) by omega]
    exact h _ (by omega)
  have g : x (j+8)=d.testBit 8 := h 8 (by decide)
  have f : x (j+9)=d.testBit 9 := h 9 (by decide)
  rw [readY,p,g,f]
  exact (label u v false).1

theorem Y.stop (h : Y x j c a) : paper x j 4=Weave.record none := by
  have p : paper x j 4=List.ofFn (fun _ : Fin 4 => false) := by
    unfold paper
    congr 1
    funext i
    rw [h _ (by omega)]
    exact (table c a false).2.2.2.1 ⟨_,by omega⟩
  rw [p]
  rfl

theorem Z.read (h : Z x j c a keep) :
    readZ x j=printed input (accept (emit c a) keep) := by
  obtain ⟨u,rfl⟩ := picked c
  obtain ⟨v,rfl⟩ := picked a
  let d := second (pick u) (pick v) keep
  have p : paper x j 8=List.ofFn (fun i : Fin 8 => d.testBit (7-i.val)) := by
    unfold paper
    congr 1
    funext i
    exact h _ (by omega)
  have g : x (j+6)=d.testBit 6 := h 6 (by decide)
  have f : x (j+7)=d.testBit 7 := h 7 (by decide)
  rw [readZ,p,g,f]
  exact (label u v keep).2

theorem room {n d : Nat} (h : Strip x j n d) (l : d<2^n) (k : Nat) :
    ∃u : Fin (2^k),Strip x j (n+k) (2^n*u.val+d) := by
  obtain ⟨u,b,y⟩ := HiddenTile.Restart.packed x (j+↑n) k
  have z : Strip x (j+↑n-↑n) n d := by rw [Int.add_sub_cancel];exact h
  have a := HiddenTile.Pace.join z y l
  rw [Int.add_sub_cancel] at a
  exact ⟨⟨u,b⟩,a⟩

theorem issue (h : Letter x j (address c a))
    (s : StripPlan.Ready x j (p c a.isSome::ps)) :
    Y (frame x 7) (j-14) c a ∧ StripPlan.Ready (frame x 7) (j-14) ps := by
  have g := table c a false
  obtain ⟨u,v⟩ := room h g.1 4
  have d := HiddenTile.Pace.join s.first v (p c a.isSome).bound
  refine ⟨(Quotient.Delay.Select.steps d 7).trim (Nat.le_refl _) (g.2.2.2.2.2.1 u),?_⟩
  exact s.again (by intro i l;change i+14<2*7 at l;omega)

theorem Y.consume (h : Y x j c a)
    (s : StripPlan.Ready x j (q c a.isSome keep::ps)) :
    Z (frame x 10) (j-13) c a keep ∧ StripPlan.Ready (frame x 10) (j-13) ps := by
  have g := table c a keep
  obtain ⟨u,v⟩ := room h g.2.1 3
  have d := HiddenTile.Pace.join s.first v (q c a.isSome keep).bound
  refine ⟨(Quotient.Delay.Select.steps d 10).trim (Nat.le_refl _) (g.2.2.2.2.2.2.1 u),?_⟩
  apply StripPlan.Ready.again s
  intro i l
  change i+13<2*10 at l
  rw [h _ (by omega)]
  exact g.2.2.2.1 ⟨_,by omega⟩

theorem Z.recover (h : Z x j c a keep)
    (s : StripPlan.Ready x j (r c a.isSome keep::ps)) :
    Letter (frame x 7) (j-12) (a.map Bool.not) ∧ StripPlan.Ready (frame x 7) (j-12) ps := by
  have g := table c a keep
  obtain ⟨u,v⟩ := room h g.2.2.1 2
  have d := HiddenTile.Pace.join s.first v (r c a.isSome keep).bound
  refine ⟨(Quotient.Delay.Select.steps d 7).trim (Nat.le_refl _) (g.2.2.2.2.2.2.2 u),?_⟩
  apply StripPlan.Ready.again s
  intro i l
  change i+12<2*7 at l
  rw [h _ (by omega)]
  exact g.2.2.2.2.1 ⟨_,by omega⟩

theorem runPart (h : Letter x j (address c a))
    (s : StripPlan.Ready x j (parts c a.isSome keep++ps)) :
    Y (frame x 7) (j-14) c a ∧
    Z (frame x 17) (j-27) c a keep ∧
    Letter (frame x 24) (j-39) (a.map Bool.not) ∧
    StripPlan.Ready (frame x 24) (j-39) ps := by
  simp only [parts,List.cons_append,List.nil_append] at s
  obtain ⟨y,d⟩ := issue h s
  obtain ⟨z,v⟩ := y.consume d
  obtain ⟨a,u⟩ := z.recover v
  rw [←Ruler.add,show j-14-13=j-27 by omega] at z
  rw [←Ruler.add,←Ruler.add,show j-14-13-12=j-39 by omega] at a u
  exact ⟨y,z,a,u⟩

end Rule30.TrackSpool.Spindle.Burst
