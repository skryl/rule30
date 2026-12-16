import Rule30.HiddenTileHollyFortyFourRun

/-! The same 928 western cells and a 687-cell periodic exterior work
for every five-bit input and every number of laps. -/
namespace Rule30.HiddenTile.Holly.Home.FortyFour.West
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines cancel)
open Rule30.Packet (Has agree evolve)
open Birch (Exterior)
open Fir (view)

def install (y : Row) (choose : List Bool → State) (a p : Nat) (l : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => y (-1-↑(a+i.val))),by rw [List.length_ofFn];exact l⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data w := List.ofFn fun i : Fin (a+60) =>
    if i.val<a then y (-↑a+↑i.val) else (code (choose w)).testBit (i.val-a)

theorem installedPatch {y : Row} {a p : Nat} (choose : List Bool → State)
    (l : 0<p) (e : Exterior y a p) (w : List Bool) :
    Ready ((install y choose a p l).row w) y (choose w) := by
  constructor
  · intro i hi
    rw [Encoding.row]
    simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    split
    · rename_i g
      simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
      rw [e.read l,show (-1:Int)-↑(a+(-↑a-i-1).toNat)=i by omega]
    rw [dif_pos (by omega),if_pos (by omega),show -(↑a:Int)+↑(i- -↑a).toNat=i by omega]
  intro i hi
  have u : width (choose w)≤60 := (by decide : ∀i : State,width i≤60) _
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),dif_pos (by omega),if_neg (by omega),
    show (0+(↑i:Int)- -↑a).toNat-a=i by omega]


private def data : Nat := 0x17699299f535b5491f971f1a72e6d73192e11e5230b48802d922ac91c33073f39a8e5bde53bfa65b22d9f2115d213e2bfb0f3ae989e0171529af7603d008ac7112f617da343e4174e7885da408d036f0fcfd6399647cbef8110d9e83d02444cc876eaf0462432b8a629717b61fd13792a5f7d7fa5aa5e7e83bda053e15c0779a2c837838181c54d03a0edcb5b541c98886432b2cdbf6931ba2faa67e995f976d8cff615ac1ab35072fc991032b6c35355cfe6241944ec78b29de2f12857f82acc69d53f041cc2fe30366944bcfd077b
private def segment : Row := fun j => data.testBit (j+1651).toNat
private def start := place circulating 0

set_option maxHeartbeats 2500000
set_option maxRecDepth 3800

private theorem same : agree 1627 (evolve data 18) (data >>> 24)=true := by decide +kernel
private theorem tail : ∀j : Fin 12,segment j.val=(code 0).testBit j.val := by decide +kernel
private theorem front : ∀j : Fin 24,
    segment (-1-↑j.val)=key.testBit (-1-↑j.val+24:Int).toNat := by decide +kernel
private theorem duplicate : ∀j : Fin 36,
    segment (-1-↑(928+j.val+687))=segment (-1-↑(928+j.val)) := by decide +kernel

private theorem finite (j : Int) (l : -1651≤j) (b : j< -24) :
    right segment 18 j=segment (j+24) := by
  have h : Has segment (-1651) (1651+12) data := by
    intro k _
    rw [segment]
    congr 1;omega
  have z := (h.after (m:=1627) 18 (by decide)).replace (Nat.le_refl _) same
  have u := z (j+1651).toNat (by omega)
  rw [Nat.testBit_shiftRight,show (-1651:Int)+↑(18:Nat)+↑(j+1651).toNat=j+↑(18:Nat) by omega] at u
  rw [right,←u,segment]
  congr 1;omega

private theorem shifted (j : Int) (b : j< -24) : right start 18 j=start (j+24) := by
  have p := placed circulating 0
  have h : Ready start (feed circulating) 0 := ⟨p.base.trans installed,p.word⟩
  have u := (advance h).base (j+24) (by omega)
  rw [slide,view,show (-6:Int)+(j+24)=j+↑(18:Nat) by omega] at u
  rw [right,u]
  exact (p.base _ (by omega)).symm

private theorem agrees (n : Nat) (l : n<1651) :
    start (-1-↑n)=segment (-1-↑n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n<24
    · rw [start,place,if_pos (by omega),installed _ (by omega),feed,Rule30.TagRelay.Direct.install,if_neg (by omega)]
      exact (front ⟨n,a⟩).symm
    apply cancel (t:=18)
    · intro k b z
      by_cases e : k≤n
      · rw [show (-1:Int)-↑n+↑k= -1-↑(n-k:Nat) by omega]
        exact ih _ (by omega) (by omega)
      let j := k-n-1
      rw [show (-1:Int)-↑n+↑k= ↑j by unfold j;omega,start,place,if_neg (by omega)]
      rw [show (↑j:Int).toNat=j by omega]
      exact (tail ⟨j,by unfold j;omega⟩).symm
    rw [shifted _ (by omega),finite _ (by omega) (by omega),
      show (-1:Int)-↑n+24= -1-↑(n-24:Nat) by omega]
    exact ih _ (by omega) (by omega)

theorem period : Exterior circulating 928 687 := by
  have d := determines (r:=start) (d:=24) (a:= -25) (t:=18) (s:=0)
    (by decide) (by decide) (by
      intro j b
      rw [shifted _ (by omega),right,Int.ofNat_zero,Int.add_zero,run];rfl)
  have h (k : Nat) : start (-1-↑(928+k+687))=start (-1-↑(928+k)) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases q : k<36
      · rw [agrees _ (by omega),agrees _ (by omega)]
        exact duplicate ⟨k,q⟩
      apply d _ (by omega) _ (by omega)
      intro n a b
      rw [show (-1:Int)-↑(928+k+687)+↑n= -1-↑(928+(k-n)+687) by omega,
        show (-1:Int)-↑(928+k)+↑n= -1-↑(928+(k-n)) by omega]
      exact ih _ (by omega)
  intro k
  have a := h k
  rwa [start,place,place,if_pos (by omega),if_pos (by omega)] at a

theorem explicit (choose : List Bool → State) (w : List Bool) :
    Ready ((install circulating choose 928 687 (by decide)).row w) circulating (choose w) :=
  installedPatch choose _ period w


def bits (v : Value) := List.ofFn fun j : Fin 5 => v.val.testBit j.val
def input (w : List Bool) : State :=
  encode ⟨Plan.Packed.pack (fun j => w[j]?.getD false) 5,Plan.Packed.pack_lt _ _⟩
def encoder := install circulating input 928 687 (by decide)

theorem selected (v : Value) : input (bits v)=encode v := by decide +revert +kernel

theorem persistent (v : Value) (n : Nat) (j : Fin 5) :
    run (encoder.row (bits v)) (792*n+3)
      (-264*↑n+↑(tap j))=v.val.testBit j.val := by
  have e := explicit input (bits v)
  rw [selected] at e
  exact recovered e _ _

end Rule30.HiddenTile.Holly.Home.FortyFour.West
