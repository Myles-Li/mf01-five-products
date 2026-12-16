import NLA.MF01.JetBlocksData19
import NLA.MF01.JetSpliceSum19

namespace MF01.JetRadix.Axial

def qb : Tables :=
  ⟨32928000,
    blocks [
      ⟨2,38,0xfb38800003ece2001c0⟩,
      ⟨1,41,0x1cb60000150⟩,
      ⟨1,45,0x1a40000010e0⟩,
      ⟨2,49,0x2c000000000e01e0000000151⟩],
    blocks [
      ⟨5,38,0x3ece2000007d9c4007007d9c413800fb38815002740d5700⟩,
      ⟨5,40,0xe5b000015072d800131056220004d01f671005b147c7001690⟩,
      ⟨5,44,0xd20000010e04ec000002a02760000146010680000620072d8001701⟩,
      ⟨7,48,0xb000000000700f000000015128000000123007800000131105a0000004d11400000005b001e000000691⟩],
    blocks [
      ⟨3,38,0x3ece2000003ece2007005e3531380⟩,
      ⟨2,39,0x396c0000a85622001310⟩,
      ⟨2,43,0x348000008703b1000002a0⟩,
      ⟨4,47,0xb000000000e01e0000000544f000000091805a000001311⟩],
    blocks [
      ⟨2,34,0xdbd174001b7a2e1c0⟩,
      ⟨3,40,0x7d9c41071a992f0015005e3530231⟩,
      ⟨3,42,0xe5b0001001f12c0000380ba9f0001c1⟩,
      ⟨3,47,0x11d40000041c009d800000a8a38c00000230⟩],
    blocks [
      ⟨0,12,0x0⟩,
      ⟨1,37,0x1f67100001⟩,
      ⟨0,12,0x0⟩,
      ⟨1,46,0x3d4000000000⟩],
    blocks [
      ⟨0,12,0x0⟩,
      ⟨1,35,0x7d9c41001⟩,
      ⟨0,12,0x0⟩,
      ⟨1,47,0x44e800001000⟩],
    blocks [
      ⟨0,12,0x0⟩,
      ⟨1,35,0x5e3530001⟩,
      ⟨0,12,0x0⟩,
      ⟨1,46,0x238c00000000⟩]⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def qbSystem : System :=
  ⟨[[(⟨0,0,0,0⟩,1)],[(⟨19,0,0,1⟩,-2)]],[[],[(⟨13,1,0,0⟩,1)]],17,qb⟩

theorem qb_checked : ∀ n : Fin 4, qbSystem.testAt (2^128) n.val=true := by decide +kernel

theorem qb_support : qbSystem.support false 3 := by
  unfold System.support valid System.normal
  decide +kernel

theorem same : matches0 az.d qb.d az.m qb.m ∧ matches0 az.d qb.d az.s qb.s ∧
    matches0 az.d qb.d az.b qb.b ∧ matches0 az.d qb.d az.l qb.l := by
  unfold matches0
  decide +kernel

end MF01.JetRadix.Axial
