import Rule30.TagRelayApexConjoinHalf

/-! Connect the unmodified pair and the comparison rows to the
two next Bobbin writes, then to the rest of the infinite orbit. -/
namespace Rule30.TagRelay.Apex.Conjoin.Half
open HiddenTile.Holly.Home.Sixteen (Ready)
open Rule30.Packet (Has)
open ForwardLoom.Bobbin (X Y)
open HiddenTile.Ivy.Fifo (Word)

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

def Socket (x : Row) (i : Value) :=
  Has x (-141) 239 (before i) ∧
  ∀d : Value, Ready (run (write x d) 161) (control 7) (label 7 (root d))

/-- A preceding command already presents both outputs literally. -/
theorem early (east : Row) (a b : Bool) :
    Pair (run (board east a b) 169582) 153 (result a b) := by
  have h := arrived (armed east a b) 9
  rw [←run_add] at h
  cases a <;> cases b <;> exact ⟨(h 16 (by decide)).symm,(h 17 (by decide)).symm⟩

theorem socket {x : Row} {i : Value} (h : Prepared x (root i)) :
    Socket (run x 118228) i := by
  have g : Ready (run x 101614) (Key6.finish.issue 1 (control 7)) (src i) := ready h 6
  have u := observed g
  have v := restored g
  rw [←run_add] at u
  exact ⟨u,fun d => by have r := v d;rw [←run_add] at r;exact r⟩

theorem generated (east : Row) (a b : Bool) :
    Socket (run (board east a b) 288134) (result a b) := by
  have h := periodic (armed east a b)
  rw [show turn (entry a b)=root (result a b) by cases a <;> cases b <;> rfl] at h
  have g := socket h
  rw [←run_add,←run_add] at g
  exact g

def observedAt (x : Row) (k : Fin 10) := decode k (raw (run x (date k)) k)
def nextRow (x : Row) := run x 16950
def lastRow (x : Row) := run x 34244
def resume (x : Row) := run x 51280
def Installed (x : Row) (d : Value) := Ready x (control 7) (label 7 (root d))

variable {x : Row} {i d : Value}

private theorem active {k : Fin 10} {s : Role} (g : Ready x (control k.val) (label k s)) :
    observedAt x k=contents k s ∧
    run x (date k) (origin k+7)=(contents k s).head?.getD false ∧
    Ready (run x (period (spins k))) (control (k.val+1))
      (label (slot (k.val+1)) (advance k s)) := by
  have h : Ready x ((key k).issue (spins k) (control (k.val+1))) (label k s) := by
    have p : slot k.val=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    have v := Stream.installed program k.val
    unfold program at v
    rw [p] at v
    exact ⟨g.base.trans v,g.word⟩
  have a : Has (run x (date k)) (origin k) 38 (message (label k s)) := by
    simpa only [Has,HiddenTile.Fir.view,Int.zero_add] using (message_at h (far _)).2
  rw [←Conjoin.step]
  exact ⟨recover a,((a 7 (by decide)).symm.trans (bit k s)),(key k).returned h⟩

private theorem second (h : Installed x d) :
    Ready (nextRow x) (control 8) (label 8 (root d)) :=
  (active (k:=7) (s:=root d) h).2.2

private theorem third (h : Installed x d) :
    Ready (lastRow x) (control 9) (label 9 (root d)) := by
  have v := (active (k:=8) (s:=root d) (second h)).2.2
  rw [nextRow,←run_add] at v
  exact v

theorem resumed (h : Installed x d) : Prepared (resume x) (turn (root d)) := by
  have v := (active (k:=9) (s:=root d) (third h)).2.2
  rw [lastRow,←run_add,show control ((9:Fin 10).val+1)=control 0 from repeats.tape] at v
  exact v

theorem heads (h : Installed x d) : run x 16642 137=low d ∧ run x 33872 165=high d := by
  have p := (active (k:=7) (s:=root d) h).2.1
  have q := (active (k:=8) (s:=root d) (second h)).2.1
  rw [nextRow,←run_add] at q
  have r : ∀u : Value,
      (contents 7 (root u)).head?.getD false=low u ∧
      (contents 8 (root u)).head?.getD false=high u := by decide +kernel
  exact ⟨p.trans (r d).1,q.trans (r d).2⟩

def sourceWord (d : Value) : Word :=
  [ [false,false,false,false,true,false,false],
    [true,false,false],
    [false,true,false,false] ][d.val]!

theorem queues (h : Installed x d) :
    observedAt x 7=sourceWord d ∧
    observedAt (nextRow x) 8=(observedAt x 7).drop 1 ++ (if run x 16642 137 then X else []) ∧
    observedAt (lastRow x) 9=(observedAt (nextRow x) 8).drop 1 ++
      (if run x 33872 165 then [false] else []) := by
  rw [(active (k:=7) (s:=root d) h).1,(active (k:=8) (s:=root d) (second h)).1,
    (active (k:=9) (s:=root d) (third h)).1,(heads h).1,(heads h).2]
  exact (by decide +kernel : ∀u : Value,
    contents 7 (root u)=sourceWord u ∧
    contents 8 (root u)=(contents 7 (root u)).drop 1 ++ (if low u then X else []) ∧
    contents 9 (root u)=(contents 8 (root u)).drop 1 ++ (if high u then [false] else [])) d

theorem future (h : Installed x d) (n : Nat) : read (resume x) n=queue (root d) (10+n) := by
  rw [readout (resumed h),queue_later]

theorem alarm (h : Installed x d) (dense : Bool) (t : Nat) :
    Beacon.found false dense (resume x) t ↔ high d=true ∧ ∃n,2≤n ∧ t=clock n+2109 := by
  rw [Conjoin.alarm (resumed h)]
  have e (n : Nat) : queue (turn (root d)) n=[] ↔ high d=true ∧ 2≤n := by
    rw [exhausted]
    have w : ∀u : Value,stop (turn (root u))=if high u then some 2 else none := by decide +kernel
    rw [w]
    cases high d <;> simp
  simp only [e]
  constructor
  · rintro ⟨n,p,g,l⟩
    exact ⟨g,n,l,p⟩
  rintro ⟨g,n,l,p⟩
  exact ⟨n,p,g,l⟩

theorem output (h : Installed x d) : run x 87811 (-884)=high d := by
  have p := mark (resumed h) 2
  rw [resume,←run_add] at p
  exact Bool.eq_iff_iff.mpr (p.trans ((by decide +kernel :
    ∀v : Value,queue (turn (root v)) 2=[] ↔ high v=true) d))

theorem socket_read (g : Socket x i) :
    Pair x 76 i ∧ Pair (run x 3) 75 i ∧ Installed (run x 164) i := by
  have v := g.2 i
  rw [stable g.1,←run_add] at v
  exact ⟨(actual g.1).1,(actual g.1).2,v⟩

/-- The two sites on the unmodified trajectory decide distinct future
appends, at different physical head sites. -/
theorem computed (east : Row) (a b : Bool) :
    let z := board east a b
    run z 288134 76=(a ^^ b) ∧ run z 288134 77=(a && b) ∧
    run z 288137 75=(a ^^ b) ∧ run z 288137 76=(a && b) ∧
    run z 304940 137=(a ^^ b) ∧ run z 322170 165=(a && b) := by
  obtain ⟨p,q,h⟩ := socket_read (generated east a b)
  have r := heads h
  simp only [←run_add] at q r
  have v := bits a b
  exact ⟨p.1.trans v.1,p.2.trans v.2,q.1.trans v.1,q.2.trans v.2,
    r.1.trans v.1,r.2.trans v.2⟩

/-- A single high cleared in the first pair suppresses either
pending append. The same ten-command cycle continues autonomously. -/
theorem clear (g : Socket x i) (l : i≠0) :
    Installed (run (Recurrent.toggle x (if low i then 76 else 77)) 164) 0 := by
  have p := g.2 0
  rcases i with ⟨i,b⟩
  have u : i≠0 := fun e => l (Fin.ext e)
  rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
  · rw [suppress x (pair g.1),←run_add] at p
    exact p
  rw [avert x (pair g.1),←run_add] at p
  exact p

theorem physical : ∃e : Encoding,∀a b : Bool,
    let z := e.row [a,b]
    let x := run z 288134
    (∀j,z j≠e.row [false,false] j ↔ j=110 ∧ a=true ∨ j=111 ∧ b=true) ∧
    Pair (run z 169582) 153 (result a b) ∧ Socket x (result a b) ∧
    (∀d,Installed (run (write x d) 161) d) ∧
    run z 304940 137=(a ^^ b) ∧ run z 322170 165=(a && b) := by
  obtain ⟨e,h⟩ := encoding
  refine ⟨e,fun a b => ?_⟩
  dsimp only
  rw [h,h,input,input]
  have p := generated (fun _ => false) a b
  refine ⟨fun j => ?_,early _ _ _,p,p.2,(computed _ _ _).2.2.2.2⟩
  rw [single]
  simp

end Rule30.TagRelay.Apex.Conjoin.Half
