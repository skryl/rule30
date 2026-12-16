import Rule30.TagRelayApexBobbinNandStamp

/-! A finite dictionary reads every ordinary binary command directly
from one row. Two local updates of sites 2 through 15 classify all
five slots of every live block and of the opener. The opener also
reads six sites from 200 through 209. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile.Holly.Home.Sixteen (Nibble code span)
open HiddenTile.Ivy.Fifo (Word config)
open ForwardLoom.Bobbin (source)
open Rule30.Packet (Has evolve)
open Plan.Packed (pack pack_bit)
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000
set_option Elab.async false

def window (z : Row) (k : Int) (n : Nat) := pack (fun j => z (k+↑j)) n
def extract (m d n : Nat) := pack (fun j => m.testBit (d+j)) n

theorem measured {x : Row} {k : Int} {d n L m : Nat} (g : Has x k L m) (u : d+n≤L) :
    window x (k+↑d) n=extract m d n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [window,extract,pack_bit,pack_bit]
  by_cases a : i<n
  · rw [g _ (by omega),Int.natCast_add,Int.add_assoc]
  simp [a]

def identify (n : Nat) : Nibble × Fin 5 :=
  match n with
  | 2 => (8,4)
  | 29 => (4,1)
  | 53 => (6,0)
  | 68 => (1,4)
  | 81 => (6,3)
  | 100 => (15,0)
  | 123 => (5,0)
  | 172 => (7,4)
  | 191 => (15,1)
  | 194 => (15,3)
  | 197 => (8,0)
  | 207 => (7,0)
  | 250 => (0,2)
  | 257 => (4,4)
  | 271 => (0,0)
  | 289 => (14,3)
  | 292 => (8,2)
  | 324 => (14,1)
  | 358 => (15,4)
  | 369 => (7,1)
  | 401 => (0,1)
  | 408 => (0,4)
  | 424 => (7,3)
  | 499 => (4,0)
  | 548 => (4,2)
  | 578 => (5,3)
  | 595 => (1,2)
  | 596 => (6,1)
  | 649 => (5,1)
  | 652 => (1,0)
  | 726 => (1,1)
  | 731 => (6,4)
  | 734 => (5,2)
  | 779 => (0,3)
  | 795 => (7,2)
  | 861 => (14,0)
  | 877 => (8,1)
  | 879 => (14,2)
  | 895 => (4,3)
  | 897 => (15,2)
  | 983 => (6,2)
  | 989 => (1,3)
  | 999 => (5,4)
  | 1011 => (14,4)
  | 1022 => (8,3)
  | _ => (5,2)

def opener (n : Nat) : Nibble :=
  match n with
  | 6 => 11
  | 7 => 12
  | 8 => 10
  | 9 => 9
  | 14 => 10
  | 15 => 9
  | 20 => 12
  | 21 => 11
  | 24 => 9
  | 25 => 10
  | 40 => 9
  | 41 => 10
  | 42 => 11
  | 43 => 12
  | 52 => 12
  | 53 => 11
  | 54 => 9
  | 55 => 10
  | 56 => 11
  | 57 => 12
  | _ => 5

def ticket (a b : Bool) : Nibble :=
  if a then if b then 12 else 11 else if b then 10 else 9

def contents (i : Nibble) (j : Fin 5) : Word :=
  let words := match i.val with
    | 0 => ["0010001000", "010001000", "10001000", "000100001000", "00100001000"]
    | 1 => ["0010000100", "010000100", "10000100", "000010001000", "00010001000"]
    | 4 => ["0100001000", "100001000", "0000100000100", "000100000100", "00100000100"]
    | 5 => ["00", "0", "", "", ""]
    | 6 => ["010000", "10000", "000000100", "00000100", "0000100"]
    | 7 => ["000100", "00100", "0100", "100", "000"]
    | 8 => ["0100000100", "100000100", "0000010000100", "000010000100", "00010000100"]
    | 9 => ["0001000010", "001000010", "01000010", "1000010", "0000100"]
    | 10 => ["0001001000", "001001000", "01001000", "1001000", "0010000"]
    | 11 => ["0010000010", "010000010", "10000010", "000001001000", "00001001000"]
    | 12 => ["0010001000", "010001000", "10001000", "000100001000", "00100001000"]
    | 14 => ["0001001000", "001001000", "01001000", "1001000", "0010000"]
    | _ => []
  words[j.val]!.toList.map (fun c => c=='1')

def literal (i : Nibble) (j : Fin 5) : CTS.Config source :=
  ⟨if i=5 ∧ 2≤j.val then ⟨2,by decide⟩ else j,contents i j⟩

def decode (x : Row) : CTS.Config source :=
  let (i,j) := identify (window (run x 2) 4 10)
  literal (if i=15 then opener (window x (200+↑j.val) 6) else i) j

private theorem eqConfig (u v : CTS.Config source)
    (p : u.phase=v.phase ∧ u.tape=v.tape) : u=v := by
  cases u;cases v;simp_all

theorem initialTable (a b : Bool) (j : Fin 5) :
    literal (ticket a b) j=config source (initial a b) j.val := by
  apply eqConfig
  decide +revert +kernel

theorem blockTable (i : Nibble) (h : i∈active) (j : Fin 5) :
    literal i j=config source (block i) j.val := by
  apply eqConfig
  decide +revert +kernel

private theorem openerTag (j : Fin 5) :
    identify (extract (evolve Land.patch (j.val+2)) (173-(j.val+2)) 10)=(15,j) := by
  decide +revert +kernel

private theorem openerData (a b : Bool) (j : Fin 5) :
    opener (extract (evolve (packet a b) j.val) 0 6)=ticket a b := by
  decide +revert +kernel

private theorem blockTag (i : Nibble) (h : i∈active) (j : Fin 5) :
    identify (extract (evolve (code i) j.val) (4-j.val) 10)=(i,j) ∧ i≠15 := by
  decide +revert +kernel

variable {x : Row} {a b : Bool} {i : Nibble}

theorem read_open (g : Dock x a b) (j : Fin 5) :
    decode (run x j.val)=config source (initial a b) j.val := by
  have p : Has x (-169) 369 Land.patch := by
    intro r l
    have e := g.1 (-369+↑r) (by omega)
    rw [HiddenTile.Fir.view,west,Land.supply,Direct.install,if_neg (by omega),
      show (200:Int)+(-369+↑r)= -169+↑r by omega,
      show ((-369:Int)+↑r+↑(369:Nat)).toNat=r by omega] at e
    exact e.symm
  have u := measured (d:=173-(j.val+2)) (n:=10)
    (p.after (j.val+2) (m:=300) (by omega)) (by omega)
  rw [show (-169:Int)+↑(j.val+2)+↑(173-(j.val+2))=4 by omega] at u
  have v := measured (d:=0) (n:=6) (g.2.after j.val (m:=6) (by omega)) (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  rw [decode,←run_add,u,openerTag]
  dsimp only
  rw [if_pos rfl,v,openerData,initialTable]

theorem read_block (g : Prepared (run x 2) i) (h : i∈active) (j : Fin 5) :
    decode (run x j.val)=config source (block i) j.val := by
  have a : 27≤span i := (by decide : ∀k : Nibble,27≤span k) i
  have p := measured (d:=4-j.val) (n:=10)
    (g.word.after j.val (m:=16) (by omega)) (by omega)
  rw [show (0:Int)+↑j.val+↑(4-j.val)=4 by omega,←run_add,Nat.add_comm 2,run_add] at p
  have u := blockTag i h j
  rw [decode,p,u.1]
  dsimp only
  rw [if_neg u.2,blockTable i h]

end Rule30.TagRelay.Apex.Bobbin.Nand
