import Rule30.MiniFront

/-!
Restoring one departure changes the low bit of every subsequent
contact. After two steps a 13-bit word, together with the common
unread background on its left, repeats every 28 ticks.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Packet Plan.Packed
open Ground (right EqualTo)

def ambient := right base 9
def alternate : Row := fun i =>
  if i < -25700 then ambient i else (0x1c5b : Nat).testBit (i+25700).toNat

theorem origin (r : Row) : front r 0 = r := by
  funext i
  simp [front,Ground.right,run]

theorem left_zero {r : Row} (h : Stable r) : EqualTo r base (-4) := by
  have e := h 0
  rwa [origin] at e

private theorem rotation (k : Nat) (i : Int) (hi : i≤ -22) :
    front ambient k i = ambient i := by
  rw [front,ambient,← Ground.add,Nat.add_comm,← forward]
  exact Spatial.cone (fun l hl => stable_base k _ (by omega))

private theorem crop {r : Row} {n m a : Nat} {i j : Int} (h : Has r i n a)
    (d : Nat) (e : i+d=j) (le : d+m≤n) : Has r j m (a >>> d) := by
  intro l hl
  rw [Nat.testBit_shiftRight,h _ (by omega)]
  congr 1;omega

private theorem raw (j : Int) (n d : Nat)
    (e : -48705+(d:Int)=j) (le : d+n+18≤48718) :
    Has ambient j n (evolve (total >>> d) 9) := by
  have a : Has base (-48705) 48718 total := by rw [witness];exact tail_block
  exact after (crop (m:=n+18) a d e (by omega)) 9 (by omega)

private theorem match_bits {r q : Row} {n a : Nat} {i j : Int} (v : Has r i n a)
    (w : Has q j n a) (k : Nat) (hk : k<n) : r (i+k) = q (j+k) :=
  (v k hk).symm.trans (w k hk)

private theorem layout :
    Has alternate (-25756) 69 0x1c5b727e74f8edfa5c := by
  have a := raw (-25756) 56 22949 (by decide) (by decide)
  have b : Has alternate (-25756) 56 0x727e74f8edfa5c := by
    intro i hi
    rw [alternate,if_pos (by omega)]
    exact a.replace (Nat.le_refl _) (by decide +kernel : agree 56 _ 0x727e74f8edfa5c=true) i hi
  have c : Has alternate (-25756+↑(56:Nat)) 13 0x1c5b := by
    intro i hi
    rw [alternate,if_neg (by omega),show (-25756+↑(56:Nat)+(i:Int)+25700).toNat=i by omega]
  exact b.append c

private def impact := Forward.Cert.edit (evolve (total >>> 22897) 9) 112 true

private theorem impact_initial (r : Row) (h : Stable r) :
    Has (restore r) (-25808) 153 impact := by
  have a := raw (-25808) 153 22897 (by decide) (by decide)
  have b : Has (right r 9) (-25808) 153 (evolve (total >>> 22897) 9) := by
    intro i hi
    rw [a i hi,ambient]
    exact Spatial.cone (fun l hl => (left_zero h _ (by omega)).symm)
  exact Forward.Cert.edited b 112 true

theorem contact_one (r : Row) (h : Stable r) :
    front (restore r) 1 (-25696) = true := by
  have a := after (impact_initial r h) 28 (m:=73) (by decide) 72 (by decide)
  have q : (evolve impact 28).testBit 72 = true := by decide +kernel
  exact a.symm.trans q

theorem contact_two (r : Row) (h : Stable r) :
    EqualTo (front (restore r) 2) alternate (-25688) := by
  have a := (after (impact_initial r h) 56 (m:=41) (by decide)).replace
    (Nat.le_refl _) (by decide +kernel : agree 41 _ 0x1c5b727e74f=true)
  have b : Has alternate (-25728) 41 0x1c5b727e74f :=
    crop layout 28 (by decide) (by decide)
  intro i hi
  by_cases lo : -25728≤i
  · have e := match_bits a b (i+25728).toNat (by omega)
    rw [show (-25808:Int)+(i+25728).toNat=i-40*↑(2:Nat) by omega,
      show (-25728:Int)+(i+25728).toNat=i by omega] at e
    exact e
  rw [alternate,if_pos (by omega),← rotation 2 i (by omega),front,front]
  apply Spatial.cone
  intro l hl
  rw [restore,Forward.put,if_neg (by omega),ambient]
  exact Spatial.cone (fun _ _ => left_zero h _ (by omega))

private theorem step_block {x : Row} (h : Has x (-25756) 69 0x1c5b727e74f8edfa5c) :
    Has (right x 28) (-25756) 29 0x1c5b727e := by
  have a := h.checked (by decide +kernel :
    Packet.check 0x27a29d93 33 69 0x1c5b727e74f8edfa5c
      [65,62,58,55,49,45,41,37,33]=true)
  have b := (a.after 1 (m:=29) (by decide)).replace (Nat.le_refl _)
    (by decide +kernel : agree 29 _ 0x1c5b727e=true)
  rw [← run_add] at b
  intro i hi
  have e := b i hi
  rw [show (-25756:Int)+↑(3*[65,62,58,55,49,45,41,37,33].length:Nat)+↑(1:Nat)+i =
      -25756+i+↑(28:Nat) by simp;omega] at e
  exact e

theorem renew {r : Row} (h : EqualTo r alternate (-25688)) :
    EqualTo (front r 1) alternate (-25688) := by
  have a : Has r (-25756) 69 0x1c5b727e74f8edfa5c :=
    fun i hi => (layout _ hi).trans (h _ (by omega)).symm
  have b : Has alternate (-25716) 29 0x1c5b727e :=
    crop layout 40 (by decide) (by decide)
  intro i hi
  by_cases lo : -25716≤i
  · have e := match_bits (step_block a) b (i+25716).toNat (by omega)
    rw [show (-25756:Int)+(i+25716).toNat=i-40*↑(1:Nat) by omega,
      show (-25716:Int)+(i+25716).toNat=i by omega] at e
    exact e
  rw [alternate,if_pos (by omega),← rotation 1 i (by omega),front,front]
  apply Spatial.cone
  intro l hl
  rw [h _ (by omega),alternate,if_pos (by omega)]

theorem spread (r : Row) (h : Stable r) (k : Nat) :
    front (restore r) k (-25696) = true := by
  have g (n : Nat) : EqualTo (front (restore r) (n+2)) alternate (-25688) := by
    induction n with
    | zero => exact contact_two _ h
    | succ n ih =>
      rw [show n+1+2=n+2+1 by omega,← nest]
      exact renew ih
  match k with
  | 0 =>
    rw [origin,restore,Forward.put,if_pos rfl]
  | 1 => exact contact_one _ h
  | n+2 => rw [g n _ (by decide)];decide +kernel

end Rule30.Diagonal.Packets.Mini.Contact
