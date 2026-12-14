import Rule30.CollisionPath

/-!
A chain of dependent reads on a single Rule 30 orbit. The first
selected bit is written into a trit, the trit chooses its next bit
from a table, and each selected value can change the final memory
address. The fixed station reports only after these computations.
-/
namespace Rule30.Collision.Branch
open Packet Plan.Packed Ruler Cmd
open Chain (Pair quietTape)
open Address (FirstAt blank)

def eta (rs : List Record) := 192+overhead rs

def guards (n : Nat) (rs : List Record) :=
  (2*eta rs+240*n+60*limit rs)/60+2

def front (n : Nat) (rs : List Record) : Int := 12+60*↑(guards n rs)-↑(eta rs)

def endp (n : Nat) (rs : List Record) : Int := front n rs+↑(span rs)+372*↑n

def store (n : Nat) (rs : List Record) (v : List Bool) :=
  List.replicate (guards n rs) blank ++ Index.memory v

def load (w : List Pair) (rs : List Record) (v : List Bool) :=
  seed (endp w.length rs) (store w.length rs v) (requests w++route rs)

def index (k : Nat) (d : Bool) (rs : List Record) := 4*k+score d rs

def tick (n : Nat) (rs : List Record) (i : Nat) :=
  eta rs + 96*guards n rs + 156*i

theorem off (n : Nat) (rs : List Record) (v : List Bool) : quietTape (store n rs v) := by
  intro p h
  rcases List.mem_append.mp h with a|a
  · rw [(List.mem_replicate.mp a).2];rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
  rfl

theorem memory (w : List Pair) (rs : List Record) (v : List Bool) :
    Chain.Tape (load w rs v) (front w.length rs) (store w.length rs v) := by
  have h := cut (requests w++route rs) [] (x:=load w rs v) (j:=endp w.length rs)
    (w:=store w.length rs v) (by rw [List.append_nil];exact prepare _ _ _)
  rw [cells_add,request_cells,show endp w.length rs-↑(372*w.length+cells (route rs))=
    front w.length rs by unfold endp span;omega] at h
  exact h

theorem exteriors (w : List Pair) (rs : List Record) (v : List Bool) (i : Int) :
    let l := front w.length rs - 156*↑(guards w.length rs+v.length)
    let r := endp w.length rs
    (i < l → load w rs v i = background (i-l)) ∧
    (r ≤ i → load w rs v i = background (i-r)) := by
  have z := tails (endp w.length rs) (store w.length rs v) (requests w++route rs) i
  rw [cells_add,request_cells,show endp w.length rs-↑(372*w.length+cells (route rs))=
    front w.length rs by unfold endp span;omega,
    show (store w.length rs v).length=guards w.length rs+v.length by
      simp [store,Index.memory]] at z
  exact z

/-- The final memory is separate from every flag and every table.
Word positions are independent of all input values. -/
theorem word (w : List Pair) (rs : List Record) (u v : List Bool) (d : Bool) :
    Has (load w rs (u++d::v)) (front w.length rs - 156*↑(guards w.length rs+u.length+1))
      156 (Chain.block (false,d)) := by
  let a := store w.length rs u
  have h := memory w rs (u++d::v)
  rw [show store w.length rs (u++d::v)=a++Index.memory (d::v) by
        simp [store,a,Index.memory,List.append_assoc]] at h
  have b := Chain.cut a (Index.memory (d::v)) h
  have e : a.length=guards w.length rs+u.length := by simp [a,store,Index.memory]
  rw [show front w.length rs - 156*↑(guards w.length rs+u.length+1) =
    front w.length rs - 156*↑a.length - 156 by omega]
  exact b.1

theorem positioned (a b : List Pair) (p : Pair) (rs : List Record) (v : List Bool) :
    let w := a++p::b
    Tape (load w rs v) (front w.length rs + ↑(span rs) + 372*↑(a.length+1))
      (store w.length rs v) (arm p.1::source p.2::(requests a++route rs)) := by
  let w := a++p::b
  have h : Tape (load w rs v) (endp w.length rs) (store w.length rs v)
      (requests b ++ arm p.1::source p.2::(requests a++route rs)) := by
    have start : requests w++route rs =
        requests b++arm p.1::source p.2::(requests a++route rs) := by
      simp [w,requests_append,requests,List.append_assoc]
    rw [← start];exact prepare _ _ _
  have c := cut (requests b) _ h
  rw [request_cells,show endp w.length rs - ↑(372*b.length)=
    front w.length rs+↑(span rs)+372*↑(a.length+1) by
      unfold endp;have e : w.length=a.length+(b.length+1) := by simp [w]
      omega] at c
  exact c

theorem inputs (a b : List Pair) (p : Pair) (rs : List Record) (v : List Bool) :
    let w := a++p::b
    let x := load w rs v
    let j := front w.length rs + ↑(span rs) + 372*↑a.length
    Has x j 292 (code (source p.2)) ∧ Has x (j+292) 80 (code (arm p.1)) := by
  have h := positioned a b p rs v
  dsimp only
  rw [Tape,width,Tape,width] at h
  let j := front (a++p::b).length rs + ↑(span rs)
  rw [show j+372*↑(a.length+1)-↑(80:Nat)=j+372*↑a.length+292 by omega,
    show j+372*↑a.length+292-↑(292:Nat)=j+372*↑a.length by omega] at h
  exact ⟨h.2.1,h.1⟩

/-- The first selected bit sits in the register when the remaining
tables are about to execute. All earlier unselected entries have been
passed with their stored bits ignored. -/
theorem branch (a b : List Pair) (d : Bool) (rs : List Record) (v : List Bool)
    (quiet : Dark a) :
    let w := a++(true,d)::b
    let t := 192+240*a.length
    let y := run (load w rs v) t
    let j := front w.length rs+↑(span rs)+↑t
    Tape y j (store w.length rs v) (route rs) ∧ Has y j 16 (trit.state (state d)) := by
  have h := positioned a b (true,d) rs v
  have q := (dark quiet).append (route_quiet rs)
  obtain ⟨r,m⟩ := activate h (off _ _ _) q
  obtain ⟨f,g⟩ := execute (cs:=requests a) (ds:=route rs) r (off _ _ _) q m
  obtain ⟨s,t⟩ := through d quiet []
  rw [List.append_nil,result] at s
  rw [List.append_nil,duration,Nat.add_zero] at t
  rw [s] at g
  rw [t,request_cells,← run_add] at f g
  let j := front (a++(true,d)::b).length rs + ↑(span rs)
  rw [show j+372*↑(a.length+1)-180+↑(240*a.length:Nat)-↑(372*a.length:Nat) =
      j+↑(192+240*a.length:Nat) by omega] at f g
  exact ⟨f,g⟩

/-- The selected path changes the actual arrival time at the memory. -/
theorem arrival (a b : List Pair) (d : Bool) (rs : List Record) (v : List Bool)
    (quiet : Dark a) :
    let w := a++(true,d)::b
    let t := eta rs + 60*index a.length d rs
    let y := run (load w rs v) t
    let j := front w.length rs + ↑t
    Chain.Tape y j (store w.length rs v) ∧ alarm y j := by
  obtain ⟨h,m⟩ := branch a b d rs v quiet
  have q := route_quiet rs
  rw [← List.append_nil (route rs)] at h q
  obtain ⟨r,f⟩ := execute (cs:=route rs) (ds:=[]) h (off _ _ _) q m
  obtain ⟨u,z⟩ := cost d rs
  rw [u] at f
  let j := front (a++(true,d)::b).length rs
  let t := eta rs + 60*index a.length d rs
  have time : 192+240*a.length+duration d (route rs)=t := by unfold t eta index;omega
  have site : j+↑(span rs)+↑(192+240*a.length:Nat)+↑(duration d (route rs))-↑(cells (route rs)) =
      j+↑t := by unfold span;omega
  rw [← run_add,time,site] at r f
  exact ⟨r,f⟩

/-- First arrival at fixed sites and preservation of the suffix. -/
theorem select (a b : List Pair) (d : Bool) (rs : List Record) (u v : List Bool)
    (quiet : Dark a) (addr : u.length=index a.length d rs) :
    let w := a++(true,d)::b
    let x := load w rs (u++v)
    let t := tick w.length rs u.length
    FirstAt x 12 t ∧ Chain.Tape (run x t) 12 (Index.memory v) := by
  let w := a++(true,d)::b
  let n := guards w.length rs+u.length
  let t := eta rs+60*u.length
  have h := arrival a b d rs (u++v) quiet
  rw [← addr] at h
  have enough : n ≤ (store w.length rs (u++v)).length := by
    simp [n,store,Index.memory,Nat.add_assoc]
  obtain ⟨r,g,e⟩ := Address.transit h.1 (off _ _ _) h.2 n enough
  have rem : (store w.length rs (u++v)).drop n=Index.memory v := by
    let z := store w.length rs u
    rw [show store w.length rs (u++v)=z++Index.memory v by
      simp [z,store,Index.memory,List.append_assoc],
      show n=z.length by simp [n,z,store,Index.memory],List.drop_left]
  have at0 : front w.length rs+↑t-60*↑n=12 := by unfold front t n;omega
  rw [at0] at r g e
  rw [rem] at r
  have clock : tick w.length rs u.length=t+96*n := by unfold tick t n;omega
  dsimp only
  rw [clock,run_add]
  refine ⟨⟨by rw [run_add];exact g,?_⟩,r⟩
  intro s hs
  by_cases first : s<t
  · apply Address.clean (memory w rs (u++v)) (off _ _ _)
    have small := score_le d rs
    have count : w.length=a.length+(b.length+1) := by simp [w]
    unfold front guards
    unfold t at first
    unfold index at addr
    omega
  rw [show s=t+(s-t) by omega,run_add]
  exact e _ (by omega)

theorem lookup (a b : List Pair) (d : Bool) (rs : List Record) (u v : List Bool)
    (z : Bool) (quiet : Dark a) (addr : u.length=index a.length d rs) :
    let w := a++(true,d)::b
    let x := load w rs (u++z::v)
    let t := tick w.length rs u.length
    FirstAt x 12 t ∧ run x t (-110)=z ∧ run x t (-102)=(!z) ∧
      run x (t+82) (-21)=true ∧ run x (t+82) (-20)=z ∧
      run x (t+82) (-19)=false ∧ run x (t+83) (-20)=(!z) := by
  obtain ⟨f,r⟩ := select a b d rs u (z::v) quiet addr
  dsimp only
  rw [run_add _ _ 82,run_add _ _ 83]
  exact ⟨f,Address.sense (w:=Index.memory v) r f.1⟩

/-- All flags clear implies silence at the station for all time. -/
theorem silent (w : List Pair) (rs : List Record) (v : List Bool) (h : Dark w) (t : Nat) :
    ¬ alarm (run (load w rs v) t) 12 := by
  have fixed : frame (load w rs v) 12 = load w rs v :=
    still _ _ _ (off _ _ _) ((dark h).append (route_quiet rs))
  have reduce (s : Nat) : frame (load w rs v) s = frame (load w rs v) (s%12) := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases lt : s < 12
      · rw [Nat.mod_eq_of_lt lt]
      rw [show s=12+(s-12) by omega,add,fixed,ih _ (by omega),
        show (12+(s-12))%12=(s-12)%12 by omega]
  intro hit
  apply Address.clean (memory w rs v) (off _ _ _) (t%12) (12-↑t+↑(t%12))
    (by unfold front guards;omega)
  intro i hi
  have e : (0x8710:Nat).testBit i = frame (load w rs v) t (12-↑t+↑i) := by
    rw [hit i hi,frame,show (12:Int)-↑t+↑i+↑t=12+↑i by omega]
  rw [e,reduce,frame,show (12:Int)-↑t+↑i+↑(t%12)=12-↑t+↑(t%12)+↑i by omega]

end Rule30.Collision.Branch
