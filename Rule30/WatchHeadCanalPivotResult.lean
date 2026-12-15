import Rule30.WatchHeadCanalPivotWitness


/-! A fixed column for the whole length. The controls and their
trial dates are fixed before the unknown missing writer is supplied.
Only literal raw bits and the launch rank enter from that input. -/
namespace Rule30.SparseTag.Octet.Pivot
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Column.Heartbeat (pulse lost breaks)
open Cable.Dual.Guard (Silent)
set_option maxRecDepth 4500

variable (n : Nat) (w : Bits)

theorem works (p : domain n w) :
    let x := code.row w
    let q := clock n w
    x=q.x ∧ (Tide.Beat.simulation Prefix.alarm).Rel (CTS.initial program w) x ∧
    q.Loaded program ∧ q.P=2^28 ∧ q.tap (address n+1)=ray n ∧
    q.tap (address n+1)+↑(time n)=point n ∧
    ((∃i,lost x i) ↔ Reaches (CTS.initial program w)) ∧
    ((∃i,lost x i) ↔ Prefix.alarm.eventually x) ∧
    ((∃i,lost x i) ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    ((∃i,lost x i) ↔ q.Mark program.size 3 (q.row (age n))) ∧
    (∀v,breaks x v ↔ v=missTime n ∧ w=intact n) := by
  have r := installedCode n w p
  have e := r.trans (actual n w).symm
  refine ⟨e,initialized n w p,loaded n w,(uniform n w).1,(uniform n w).2,location n w,
    ?_,?_,?_,?_,?_⟩
  · rw [r,loss n p,source n p]
  · rw [r,loss n p,result n p]
  · rw [r,loss n p,←result n p,←actual n w]
    exact observer n w p
  · rw [r,loss n p]
    exact (parsed n w p).symm
  intro v
  rw [r,exactBreak n p]

theorem common (v : Bits) (t : Nat) (i : Int)
    (l : t≤tempo n) (h : i<142+72*↑(tempo n)+32*↑t) :
    run (physical n w) t i=run (physical n v) t i := by
  have e : i<Key.address (Cable.Oscillator.count (tempo n))-32*↑(tempo n-t) := by
    unfold Key.address Cable.Oscillator.count Rotor.Front.Pair.Compass.Queue.Flare.gate
    omega
  have p {x : Row} (f : Cable.Oscillator.calibrated x (tempo n)) :
      Base (run x t) (Key.address (Cable.Oscillator.count (tempo n))-32*↑(tempo n-t))
        (37-71*↑(tempo n-t)) := by
    apply Back.past (t:=tempo n-t)
    rw [←run_add,Nat.add_sub_of_le l]
    exact Key.base f
  rw [p (synced n w) i e,p (synced n v) i e]

theorem positiveEdits :
    let q := clock n (intact n)
    q.RawReport (shape program) 3 (index n) 0 ∧
    (∀j<index n,¬q.RawReport (shape program) 3 j 0) ∧
    q.Mark program.size 3 (q.row (age n)) ∧
    ¬q.Mark program.size 3 (Fork.viewed q (address n+1) (time n) 0) ∧
    breaks q.x (missTime n) ∧
    Silent (Fork.cut q (address n+1) (time n)) (time n) ∧
    ∀v<count n,∀j : Bool,Silent (edited n (intact n) v j) (time n+9*v) := by
  have f := generatedFirst n
  have g := (positive n).2.2.2.1
  rw [←actual n (intact n)] at g
  exact ⟨f.1,f.2.1,f.2.2.2,erased n,g,intervention n,
    fun _ l j => essential n l j⟩

theorem continuing (p : domain n w) (e : w≠intact n) :
    let q := clock n w
    (∀k,¬q.RawReport (shape program) 3 k 0) ∧
    (∀k,∃j≥k,Tide.writes (state program w j)) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x := by
  refine ⟨fun k l => e ((source n p).mp ⟨k,(reports n _ k).mp l⟩),recurring n w p e,?_⟩
  rw [actual]
  exact ⟨(allTime n p e).2.1,fun f => e ((result n p).mp f)⟩

theorem primary :
    let v := control n
    let q := clock n v
    let y := Fork.cut q (address n+1) (time n)
    domain n v ∧ v.length=size n ∧ q.P=2^28 ∧ q.tap (address n+1)=ray n ∧
    sample n v (point n)=false ∧ (∀j b u,q.parse (q.row (age n)) j (b::u)=false) ∧
    (∀k<count n,let x := stage n v k
                let m := cell n k
                let p := Cable.Duplex.read x m
                p.1=p.2 ∧ x m=false ∧ run x 9 (m-7)=false) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x ∧
    Prefix.alarm.eventually y ∧ ∃j,lost y j := by
  have c := continuing n (control n) (validControl n) (differs n _)
  exact ⟨validControl n,missingLength n _,(uniform n _).1,(uniform n _).2,
    (contact n _).trans (low n).2,noOpen n _,controlRun n,
    c.2.2.1,c.2.2.2,restore n⟩

theorem bothNeeded (u : 0<n) :
    (∃v,domain n v ∧ v≠intact n ∧ sample n v (point n)=false ∧
      Cable.Duplex.valid (trials n v)=true) ∧
    (∃v,domain n v ∧ v≠intact n ∧ sample n v (point n)=true ∧
      Cable.Duplex.valid (trials n v)=false) := by
  refine ⟨⟨control n,validControl n,differs n _,(contact n _).trans (low n).2,selectedPass n⟩,?_⟩
  have g := (many n).1
  obtain ⟨i,p⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (show 0<(exposed n).length by omega))
  obtain ⟨l,z,_,_,_,h,_⟩ := identify n i p
  exact ⟨_,.inl (.inr ⟨i,l,z,rfl⟩),distinct n i z l,h,no n i z l⟩

theorem sites {i j : Nat} {p q : Bool} (h : i≠j) :
    operand n (i+1) p≠operand n (j+1) q := by
  unfold operand Cable.Duplex.site cell
  cases p <;> cases q <;> simp only [show Bool.toNat true=1 from rfl,
    show Bool.toNat false=0 from rfl] <;> omega

theorem arbitrary (d : Nat) :
    d≤(exposed (8*d)).length ∧ (exposed (8*d)).Nodup ∧
    ∀i,i∈exposed (8*d) → Witness (8*d) i := by
  obtain ⟨g,s⟩ := many (8*d)
  exact ⟨by omega,s⟩

end Rule30.SparseTag.Octet.Pivot
