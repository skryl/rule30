import Rule30.QuickLibrarySteerPicketCascadeRoute

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cascade
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Two physical inputs drive the upstream station.
The raw bit at site 16 reports all nonzero inputs. The intermediate
station at site 9 receives only one of those cases. -/

def code (a b : Bool) := 0x12e17efd ||| (a.toNat <<< 19) ||| (b.toNat <<< 20)

def seed (a b : Bool) (u : Row) : Row := fun i =>
  if i<0 then stock i else if i<33 then (code a b).testBit i.toNat else u (i-33)

def length (a b : Bool) := if a then (if b then 4 else 5) else if b then 9 else 7
def dest (a b : Bool) := if a then (if b then 13 else 14) else if b then 8 else 13

def path : Bool → Bool → Nat → Nat × List Nat
  | false,false,0 => (33,[0x12e17efd])
  | false,false,1 => (29,[0x1d6f7efd])
  | false,false,2 => (29,[0xe277efd,0x16277efd,0x1e277efd])
  | false,false,3 => (27,[0x4f97efd])
  | false,false,4 => (26,[0x20a7efd])
  | false,false,5 => (24,[0xa52efd])
  | false,false,6 => (24,[0x73dafd])
  | false,false,7 => (25,[0x4b1efd,0x8b1efd,0x14b1efd,0x18b1efd,0x1cb1efd])
  | true,false,0 => (33,[0x12e97efd])
  | true,false,1 => (29,[0x1dde7efd])
  | true,false,2 => (25,[0x1412efd])
  | true,false,3 => (24,[0x53dafd])
  | true,false,4 => (24,[0x2b1efd])
  | true,false,5 => (25,[0x36fafd,0xb6fafd,0x136fafd,0x1b6fafd])
  | false,true,0 => (33,[0x12f17efd])
  | false,true,1 => (29,[0x1c227efd])
  | false,true,2 => (27,[0x50f2efd])
  | false,true,3 => (27,[0x1995afd])
  | false,true,4 => (25,[0x11d9efd])
  | false,true,5 => (23,[0x425afd])
  | false,true,6 => (23,[0x57defd,0x77defd])
  | false,true,7 => (21,[0x15cefd])
  | false,true,8 => (21,[0x1e32fd])
  | false,true,9 => (22,[0x53cfd,0x153cfd,0x253cfd,0x353cfd])
  | true,true,0 => (33,[0x12f97efd])
  | true,true,1 => (29,[0x1c8a7efd])
  | true,true,2 => (28,[0x7052efd])
  | true,true,3 => (28,[0x7d3dafd,0xbd3dafd,0xfd3dafd])
  | true,true,4 => (25,[0x12b1efd])
  | _,_,_ => (0,[])

def check (a b : Bool) (n : Nat) :=
  let p := path a b n
  let q := path a b (n+1)
  let r := sheet (dest a b)
  p.2.all fun z =>
    (decide (n<length a b) && decide (16<p.1 ∧ z.testBit 2=true ∧ z.testBit 9=true ∧
      (n=1 → z.testBit 16= !(a || b))) &&
      Cone.anyOf (4+p.1) (join 1 4 15 z) 4 q.1 q.2) ||
    decide (length a b=n ∧ p.1=r.1 ∧ z∈r.2)

theorem checks : ∀a b : Bool,
    path a b 0=(33,[code a b]) ∧
    (code a b).testBit 16=true ∧ (code a b).testBit 19=a ∧ (code a b).testBit 20=b ∧
    1<length a b ∧ length a b<10 ∧ dest a b<15 ∧
    ∀i : Fin 10,check a b i.val=true := by decide +kernel

structure Node (x : Row) (a b : Bool) (n : Nat) : Prop where
  head : Head x
  state : ∃z∈(path a b n).2,Has x 0 (path a b n).1 z

variable {x : Row} {a b : Bool} {n : Nat}

theorem Node.move (h : Node x a b n) (l : n<length a b) :
    x 2=true ∧ x 9=true ∧ (n=1 → x 16= !(a || b)) ∧
      Node (run x 4) a b (n+1) := by
  obtain ⟨z,v,hz⟩ := h.state
  obtain ⟨_,_,_,_,_,m,_,p⟩ := checks a b
  have r := p ⟨n,by omega⟩
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨_,k,q,f,t⟩,u⟩ := (r z v).resolve_right (by rintro ⟨x,_⟩;omega)
  have g : x 2=true := (hz 2 (by omega)).symm.trans q
  have y := Cone.choices (h.head.data hz) u
  rw [show (-4:Int)+↑(4:Nat)=0 by decide] at y
  exact ⟨g,(hz 9 (by omega)).symm.trans f,fun i => (hz 16 k).symm.trans (t i),h.head.next g,y⟩

theorem Node.last (h : Node x a b (length a b)) : Page x (dest a b) := by
  obtain ⟨z,v,hz⟩ := h.state
  obtain ⟨_,_,_,_,_,m,l,p⟩ := checks a b
  have r := p ⟨length a b,m⟩
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨_,k,q⟩ := (r z v).resolve_left (by rintro ⟨⟨e,_⟩,_⟩;omega)
  rw [k] at hz
  exact ⟨h.head,l,z,q,hz⟩

theorem initial (a b : Bool) (u : Row) : Node (seed a b u) a b 0 := by
  constructor
  · intro i l
    by_cases e : i<0
    · rw [seed,if_pos e]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> cases a <;> cases b <;> rfl
  rw [(checks a b).1]
  refine ⟨code a b,List.mem_cons_self,?_⟩
  change Has (seed a b u) 0 33 (code a b)
  intro i l
  rw [seed,if_neg (by omega),if_pos (by omega),show (0+↑i:Int).toNat=i by omega]

theorem Node.at (h : Node x a b 0) (n : Nat) (l : n≤length a b) :
    Node (run x (4*n)) a b n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact ((ih (by omega)).move (by omega)).2.2.2

theorem Node.source (h : Node x a b 0) :
    x 19=a ∧ x 20=b ∧ x 16=true ∧ run x 4 16= !(a || b) := by
  have p := h.state
  obtain ⟨u,g,f,v,l,_⟩ := checks a b
  rw [u] at p
  have a : Has x 0 33 (code a b) := by simpa using p
  exact ⟨(a 19 (by decide)).symm.trans f,(a 20 (by decide)).symm.trans v,
    (a 16 (by decide)).symm.trans g,((h.at 1 (by omega)).move l).2.2.1 rfl⟩

end Rule30.Quick.Seven.Library.Steer.Picket.Cascade
