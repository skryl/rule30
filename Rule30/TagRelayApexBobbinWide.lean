import Rule30.TagRelayApexBobbinAlarm

/-! A five-tap enlargement of the same stationary FIFO installation.
The three-high inputs 321, 322 and 323 enter the same two-high register.
All five head residues occur, including a zero at write position one. -/
namespace Rule30.TagRelay.Apex.Bobbin.Wide
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (State scan pop)
open Recurrent (toggle)
set_option maxHeartbeats 2000000

def domain : List Nibble := labels++[2,9,10,13,15]
def entry (i : Nibble) : State :=
  match i.val with
  | 2 => ⟨4,[3,2,3]⟩
  | 9 => ⟨1,[0]⟩
  | 10 => ⟨0,[3,0]⟩
  | 13 => ⟨4,[3,2,1]⟩
  | 15 => ⟨4,[3,2,2]⟩
  | _ => state i

def choose (s : State) : Nibble :=
  (domain.find? (fun i => decide (entry i=s))).getD 5

def code (z : Row) : Nat :=
  (z 179).toNat+2*(z 181).toNat+4*(z 203).toNat+8*(z 208).toNat+16*(z 210).toNat

def parse (z : Row) : State :=
  match code z with
  | 20 => ⟨0,[4]⟩
  | 6 => ⟨0,[2,3]⟩
  | 4 => ⟨0,[3,1]⟩
  | 18 => ⟨1,[1]⟩
  | 0 => ⟨1,[3]⟩
  | 7 => ⟨0,[2,2]⟩
  | 24 => ⟨0,[2,1]⟩
  | 10 => ⟨0,[1,1]⟩
  | 21 => ⟨0,[1,2]⟩
  | 29 => ⟨4,[3,2,3]⟩
  | 1 => ⟨1,[0]⟩
  | 8 => ⟨0,[3,0]⟩
  | 31 => ⟨4,[3,2,1]⟩
  | 28 => ⟨4,[3,2,2]⟩
  | _ => ⟨2,[]⟩

theorem lookup (i : Nibble) (h : i∈domain) :
    move i∈domain ∧ entry (move i)=pop (entry i) ∧ choose (entry i)=i ∧
    ((entry i).ones=[] ↔ i=5) ∧ parse (model i)=entry i := by decide +revert +kernel

theorem agrees (i : Nibble) (h : i∈labels) :
    i∈domain ∧ entry i=state i := by decide +revert +kernel

theorem all_heads :
    ∀r : Fin 5,∃i : Nibble,i∈domain ∧ (entry i).ones.head?=some r := by decide +kernel

variable {x y : Row} {i : Nibble} {w : Word}

theorem closure (h : i∈domain) (n : Nat) :
    position i n∈domain ∧ entry (position i n)=Source.pops (entry i) n := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    rw [next,Source.pops,←ih.2]
    exact ⟨(lookup _ ih.1).1,(lookup _ ih.1).2.1⟩

theorem parse_eq (a : x 179=y 179) (b : x 181=y 181) (c : x 203=y 203)
    (d : x 208=y 208) (e : x 210=y 210) : parse x=parse y := by
  have u : code x=code y := by rw [code,code,a,b,c,d,e]
  unfold parse
  rw [u]

theorem reading (g : Prepared x i) (h : i∈domain) (n : Nat) :
    parse (sample x n)=entry (position i n) := by
  rw [←(lookup _ (closure h n).1).2.2.2.2,sample,run_add]
  apply parse_eq <;> apply bits (launch (ready g n)) <;> decide

theorem changed (g : Prepared x i) (j : Int) :
    parse (toggle (run x 17132) j)=parse (toggle (model i) j) := by
  have a := bits (launch g)
  apply parse_eq <;> simp only [toggle] <;> rw [a _ (by decide) (by decide)]

theorem advance (g : Prepared x i) (h : i∈domain) (n : Nat) :
    parse (sample x (n+1))=pop (parse (sample x n)) := by
  rw [reading g h,reading g h,next]
  exact (lookup _ (closure h n).1).2.1

theorem source_read (g : Prepared x i) (h : i∈domain) (e : scan 0 w=entry i) (n : Nat) :
    parse (sample x n)=ForwardLoom.Bobbin.Fifo.read w (Source.date w n) := by
  rw [Source.current,e,reading g h,(closure h n).2]

theorem encoding : ∃e : Encoding,∀(w : Word) (i : Nibble),i∈domain →
    scan 0 w=entry i → Prepared (e.row w) i := by
  obtain ⟨e,h⟩ := (repeats 1).encoding (by decide) (fun w => choose (scan 0 w))
  refine ⟨e,fun u j a d => ?_⟩
  have g := h u
  rwa [d,(lookup _ a).2.2.1] at g

theorem exhaustion (g : Prepared x i) (h : i∈domain) (e : scan 0 w=entry i)
    (dense : Bool) :
    (∃t,Beacon.found false dense x t) ↔ ∃t,line source w t=[] := by
  rw [Source.halt,e]
  have a (n : Nat) : (Source.pops (entry i) n).ones=[] ↔ position i n=5 := by
    rw [←(closure h n).2]
    exact (lookup _ (closure h n).1).2.2.2.1
  constructor
  · rintro ⟨t,p⟩
    obtain ⟨n,_,q⟩ := (alarm g dense t).mp p
    exact ⟨n,(a n).mpr q⟩
  rintro ⟨n,p⟩
  exact ⟨_,(alarm g dense _).mpr ⟨n,rfl,(a n).mp p⟩⟩

end Rule30.TagRelay.Apex.Bobbin.Wide
