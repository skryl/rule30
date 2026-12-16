import Rule30.DoubleRelayReelStationRewriteRoute

/-! A closed interface on the row of the tape itself. It permits
every valid queue to replace any other. One fixed period of ordinary
Rule 30 then gives the same interface on the actual successor queue. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open HiddenTile HiddenTile.Holly.Home
open CyclicScan.Twin (after combine)
open Siren (busy)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- The tape and its physical context at the time of the rewrite. -/
def Slot (d : Form) (z : Row) :=
  ∃s : Form,∃x i short,s.ready x i ∧ z=edit s d short x

variable {x y z : Row} {s d : Form} {h : Bool} {i : Nat}

theorem launched (d : Form) (short : Bool) (g : Prepared x y s.pair true h) :
    Nine.Launched (Fir.view (run (edit s d short x) 756) (-766)) 1027 (phase d.pair)
      (Holly.batch Nine.land (landing h y)) := by
  have v := Nine.climbed (i:=phase d.pair) (y:=Nine.arm 1027 (Holly.batch Nine.land (landing h y)))
    (sent d short g)
  have e : Fir.view (run (Fir.view (run (edit s d short x) 116) (-126)) 640) (-640)=
      Fir.view (run (edit s d short x) 756) (-766) := by
    funext j
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  exact ⟨by decide,e ▸ v⟩

theorem landed (d : Form) (short : Bool) (g : Prepared x y s.pair true h) :
    Holly.Held (Fir.view (run (edit s d short x) 12051) 14) (landing h y) (arrives d.pair) := by
  let v := Fir.view (run (edit s d short x) 756) (-766)
  have a := (launched d short g).receive
  have w := Nine.landed (x:=Nine.port v 1027) (y:=landing h y) (i:=phase d.pair) ⟨a.1,a.2⟩
  have e : Recurrent.frame (Nine.port v 1027) 5=Fir.view (run (edit s d short x) 12051) 14 := by
    funext j
    rw [Recurrent.frame,Nine.port.actual,Fir.view_run,←run_add]
    unfold v
    rw [Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view]
    congr 1
    omega
  rw [e] at w
  exact w

theorem returned (d : Form) (short : Bool) (g : s.ready x i) :
    d.next.ready (run (edit s d short x) 12074) (i+1) := by
  have a : Holly.Held (after (edit s d short x) 12051 14) (landing true (tape busy (i+1)))
      (arrives d.pair) := landed d short (Live.ready g)
  obtain ⟨l,w⟩ := lowered (p:=d.pair) (y:=(Feed.restore true).load (tape busy (i+1))) a
  have v := finished l w
  rw [combine,combine,show after (edit s d short x) (12051+(8+15)) (14+(-3+ -11))=
      run (edit s d short x) 12074 by
    funext j;rw [CyclicScan.Twin.after,ForwardLoom.Braid.view,
      show (14:Int)+(-3+ -11)+j=j by omega],
    show Nand.update d.pair=d.next.pair by cases d <;> rfl] at v
  exact ⟨v.1,v.2⟩

theorem install (g : s.ready x i) : Slot s (run x 154) :=
  ⟨s,x,i,false,g,(unchanged (Live.ready g) false).symm⟩

theorem read (g : Slot s z) : decode z=s.word := by
  obtain ⟨p,x,i,b,_,rfl⟩ := g
  exact written p s b x

theorem receive (g : Slot s z) : Siren.get (run z 12051)=Siren.arrived s.pair := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  exact Siren.payload (landed s b (Live.ready r))

theorem reload (g : Slot s z) (d : Form) : Slot d (write d.byte z) := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  refine ⟨p,x,i,false,r,?_⟩
  have q : payload p d false=d.byte := by cases p <;> cases d <;> rfl
  funext j
  rw [edit,edit,q,write,write,write]
  split <;> rfl

theorem successor (g : Slot s z) : Slot s.next (run z period) := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  rw [show period=12074+154 by rfl,run_add]
  exact install (returned s b r)

theorem closed (g : Slot s z) (n : Nat) : Slot (s.atStep n) (run z (period*n)) := by
  induction n with
  | zero => simpa using g
  | succ n ih => rw [Nat.mul_succ,run_add];exact successor ih

theorem loop (g : Slot s z) (n : Nat) :
    decode (run z (period*n))=(iterateSource CTS.next s.config n).tape := by
  rw [source]
  exact read (closed g n)

theorem recoded (g : Slot s z) (d : Form) (n : Nat) :
    decode (run (write d.byte z) (period*n))=(iterateSource CTS.next d.config n).tape :=
  loop (reload g d) n

theorem physical (g : Slot s z) (n : Nat) :
    run z (period*n) (-69)=true ↔ (iterateSource CTS.next s.config n).tape.head?=some true := by
  rw [←loop g,decode]
  split
  · simp_all
  split <;> simp_all

theorem separate (s d : Form) (n : Nat) :
    (s.atStep n).word=(d.atStep n).word ↔ s=d := by
  have a (s d : Form) : s.next.word=d.next.word ↔ s.word=d.word :=
    by cases s <;> cases d <;> decide
  induction n with
  | zero => cases s <;> cases d <;> decide
  | succ n ih => rw [Form.atStep,Form.atStep,a];exact ih

theorem causal (g : Slot s z) (h : s≠d) (n : Nat) :
    decode (run (write d.byte z) (period*n))≠decode (run z (period*n)) := by
  rw [recoded g,loop g,source,source]
  exact fun e => h ((separate d s n).mp e).symm

theorem changeOne (g : s.ready x i) (h : s≠d) (v : s≠.one ∨ d≠.three) :
    let z := edit s d true x
    (∀j,z j≠run x 154 j ↔ j=place s d) ∧ Slot d z ∧
    ∀n,decode (run z (period*n))≠decode (run (run x 154) (period*n)) := by
  have q : Slot d (edit s d true x) := ⟨s,x,i,true,g,rfl⟩
  refine ⟨single (Live.ready g) h v,q,?_⟩
  intro n
  rw [loop q,loop (install g),source,source]
  exact fun e => h ((separate d s n).mp e).symm

end Rule30.DoubleRelay.Reel.Station.Rewrite
